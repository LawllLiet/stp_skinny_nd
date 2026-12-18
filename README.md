# SKINNY-64-192 五色布尔模型

这份实现对应大纲第 2–10 节。非匹配轮使用第 7 节的六种 MC 选择，匹配轮使用 GF(2) 秩查表。程序独立于两份旧实现，不加载旧的逐门 MC 或子空间 MC。

## 快速运行

使用 Python 3.9 或更新版本，仅依赖标准库。当前 Mac 的项目目录已配好 STP 2.4.1 轻量前端。下列命令先运行一个包含正向、逆向和跨零轮接线的四轮样例，再复核其完整赋值。

```bash
cd /Users/grandkinez/Downloads/codex_skinny_lin/stp_skinny_boolean
python3 solve_stp.py --tr 4 --ini 3 --mat 1 --time 10
python3 solve_stp.py --verify stp_solutions/TR4_ini3_mat1.json
python3 -m unittest discover -v
```

直接运行 `python3 solve_stp.py` 默认检查两轮，起始轮为 0，匹配轮为 1。已生成的样例在 `../output/stp_skinny_boolean/`，可直接查看其中的 `TR4_ini3_mat1.txt` 或用 `--verify` 复核同名 JSON。

## 参数和常用命令

| 参数 | 作用 |
| --- | --- |
| `--tr T --ini I --mat M` | 总轮数为 2 到 128。轮号从 0 开始，I、M 必须不同且都小于 T。 |
| `--all` | 枚举全部 T(T−1) 个切分，并在求解后汇总各切分结果。 |
| `--time S` | 每个切分共用 S 秒求解时间，默认 120 秒，0 表示不限时。 |
| `--no-gnd` | 强制非匹配轮的三类猜测标签全部为零。默认开启 GnD。 |
| `--threshold K N0 N` | 只做一次固定阈值判定。K 为 1 到 16，N0 和 N 各为 0 到 2。 |
| `--write-only` | 仅导出 SMT-LIB2 文件。未指定阈值时保留正收益约束，允许任意合法的 LIN 次数。 |
| `--solver PATH` 或 `--stp PATH` | 指定可执行文件，支持 `stp`、`stp_simple` 和 `z3`。 |
| `--outdir DIR` | 默认写入本脚本旁的 `stp_solutions/`。重复运行同一组参数会覆盖同名文件。 |
| `--verify FILE` | 独立复核单个有解的 JSON，无需调用求解器。 |

以下命令依次演示全切分、固定阈值和只导出基础公式。

```bash
python3 solve_stp.py --tr 2 --all --time 10
python3 solve_stp.py --tr 4 --ini 3 --mat 1 --threshold 10 1 2 --no-gnd
python3 solve_stp.py --tr 23 --ini 2 --mat 12 --write-only
```

## 如何读结果

- `.txt` 按每轮传播方向并排显示 4×4 状态，列出三条 TK、LIN 位置、GnD 标签、ART 消耗、各列 MC 选择和匹配量。MC 选择按蓝色、红色排列。逆向轮沿用模板名称，输入和输出都按行号 `(1, 0, 3, 2)` 重排。
- `.json` 的 `queries` 记录每次查询的参数、状态和用时。有解时，`threshold` 是产生该解的查询，`score` 是复算得到的实际分数，`values` 保存包括计数器在内的所有变量。查询阈值可以低于实际分数。
- `.smt2` 保存产生所选解的查询。未找到解时保存最后一次查询。全切分的 `Result_TR*.json` 只含摘要，复核时请使用各切分的 JSON。

固定查询的 `sat` 仅表示存在满足该阈值的赋值。优化时，`optimal` 表示在相应模型范围内已确定最优值，`feasible_unproven` 表示保留了已复核的可行解但尚未证明最优。`unsat` 表示相应约束无解，优化时包含正收益条件。`unknown` 或 `timeout` 表示仍未确定。求解器异常、缺少变量、赋值与模型不符都会报错退出。

## 模型与检查

- `model_stp.py` 为颜色、标签和选择位声明 1 位位向量。初始状态和三条起始 TK 只允许灰、蓝、红。状态轮号闭环，TK 单独延展到第 T 层。SC 的绿色格启用 LIN 时保留绿色，否则变白。ART 按传播输入将消耗分到 ENC 或 KSA。匹配轮保留正向 SC、ART 和 SR，跳过 GnD 和普通 MC。
- MC 对每色恰选 `0/A/C/D/AC/CD` 之一，使用两个一元位计费。同一约束使两个输出失色时只收费一次。匹配查表由白色输入列和白色输出的单位向量做 GF(2) 消元生成。
- 所有计数先零扩展到 16 位，再用二元 `bvadd` 求和。阈值比较将各项消耗放到不等式右侧，避免无符号减法下溢。
- `solve_stp.py` 按精确次序二分搜索 48 个候选值。令 α = log₂(3)/4，阈值为 K − N0·α，实际 LIN 次数为 N。两侧整数下界为 K + [N > N0]，匹配侧下界始终为 K。例如 `--threshold 10 1 2` 对应三项下界 11、11、10。优化时只要一个 N 可行即可接受阈值，三个 N 都无解才能排除阈值。已复核的实际分数也可提高下界。
- 原有的 `audit.py` 独立按投影向量张成空间检查 MC，按核空间大小复算匹配量，并逐轮检查颜色、所有计数和分数。`--verify` 只复核保存的可行赋值，不重新证明最优性。

测试覆盖每个方向和颜色的 117 种合法 MC 输入与选择、256 个匹配掩码、全部 625 种 ART 输入颜色、48 个目标阈值、超时与未知状态、跨零轮接线以及篡改赋值后的拒绝行为。没有安装的外部求解器对应的测试会跳过。

模型只描述颜色依赖与局部自由度。SAT 结果不能证明真实 S 盒取值、hint、猜测及全部方程同时相容，也不能据此推断真实攻击复杂度。

## 求解器环境

自动查找顺序为 PATH 中的 `stp`、`stp_simple`，本机项目内的 `.tools/bin/stp_simple`，最后是 PATH 中的 `z3`。本地运行环境面向 Apple Silicon macOS，由 STP 2.4.1、MiniSat 2.2.1、CryptoMiniSat 5.18.1 和 GMP 6.3.0 组成。启动脚本仅为子进程设置动态库目录，许可证保存在 `.tools/licenses/`。该目录已排除在版本控制之外，换机时可通过 `--solver` 选择本机安装的求解器。导出、复核及局部真值表测试不要求安装求解器。
