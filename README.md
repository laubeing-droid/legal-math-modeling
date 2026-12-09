# Legal Math Modeling · LEGAL·MATH 统一法律数学 · 证明层

**中国法的体系化建模**：把中国成文法的道义逻辑、事实与证据准入、论证语义、期间计算、概率校准写成 Lean 4 数学命题，用机器逐条验证——验证到哪一句，就只声称哪一句。

`Lean 4 + Mathlib` · **663** 个 Lean 源文件 · **7300+** 条 theorem 声明 · **476** 条 axiom 审计定理 · 2026-06-15 公开建仓 · 全程 CI 留痕

[English](README_EN.md) ｜ [理论层 · theory-foundations](https://github.com/laubeing-droid/legal-math-theory-foundations) ｜ [内核层 · juris-calculus](https://github.com/laubeing-droid/juris-calculus)

---

## 一、数学建设到哪了

- **统一理论 ULM01–16**：十六篇主论文构成同一类型宇宙的卷章结构——道义四模态（义务/禁止/许可/构成性）、事实与证据准入、论证语义（Dung 攻击-击败框架）、概率校准、增量经验 Banach 不动点、理论组合闭环。
- **跨法域对齐（结构统一完成）**：中国大陆、香港、美国联邦三法域在同一数学框架与 16 轴错法体系下对齐（中 649 / 美 940 / 港 208 条，美国册逐条挂 638 条中国法对照），法域差异以显式结构表达；跨法域 Jurisdiction 数学对象在建，语义对齐约束框架见 [PRC-US-Legal-Semantic-Alignment-Framework](https://github.com/laubeing-droid/PRC-US-Legal-Semantic-Alignment-Framework)。
- **前沿面已铺开**：概率与胜诉率校准（β 后验更新、Brier 分解、Cantelli 界、防泄漏切分）、神经网络证明面（Leshno 万能逼近判据、ReLU 网显式构造、网络输出＝胜诉概率）、当事人行为与博弈（制裁威慑均衡、混合 Nash 存在性）——概率/校准线 619 条、行为/博弈线 1009 条定理名命中，均有中国法条锚点（如《民法典》第 585 条违约金酌减的概率桥）。
- **当前前沿：反向收敛数学**。数学统一完成后，施工方向转为自**法理学**与**软件工程**两个方向收敛数学——法理边界约束模型形状（什么该建模、什么留白给法官），软件工程管线约束模型落地（什么能编译、什么可审计）。

`legal-math-modeling` 是证据范围受限的法律推理形式化规范仓库。Lean 证明的是仓库中明确写出的数学命题，不等于证明整个法律系统、生产运行时或具体法律结论正确。

## 二、体系全景：已进入系统整合阶段

LEGAL·MATH 不是单个仓库，是一条从数学理论到律师工作现场的全栈管线：

| 层 | 仓库 | 现状 |
|---|---|---|
| 理论 | [legal-math-theory-foundations](https://github.com/laubeing-droid/legal-math-theory-foundations) | 法律数学总谱、七步路线、中/美/港三部《实务错法地图》（649 条） |
| **证明（本仓）** | **legal-math-modeling** | **ULM01–16 · JurisLean · 7300+ 定理声明 · 476 条 axiom 审计** |
| 内核 | [juris-calculus](https://github.com/laubeing-droid/juris-calculus) | jc 5.0.2：pip 可装，CLI/Python/MCP 三入口，124 个确定终态，审计包逐字节回放 |
| 工作台 | [unified-legal-ai-cn](https://github.com/laubeing-droid/unified-legal-ai-cn) | ULA 律师诉讼全流程 AI 工作台（WorkBuddy 多 Expert 并行） |
| 办案插件 | legal-harness | WorkBuddy 法律办案插件（预审稿流水线，本地形态） |
| 数据 | [legal-cn-core-codices](https://github.com/laubeing-droid/legal-cn-core-codices) | 中国法律法规、司法文件与官方案例的本地标准化数据工程 |
| 隐私 | [legal-cn-anonymizer](https://github.com/laubeing-droid/legal-cn-anonymizer) | 法律文书本地脱敏：事项级假名化、DPAPI 映射库、独立核验 |
| 记忆 | [TencentDB-Agent-Memory](https://github.com/laubeing-droid/TencentDB-Agent-Memory) | 团队级 Agent 记忆枢纽：对话/文档/代码转四类记忆资产 |
| 引注核验 | [juscite](https://github.com/laubeing-droid/juscite) | 法源引注核验产品线，逐票状态公开 |

**当前阶段：系统整合**——路线为系统内核 → 工作台 → 数据库 → 记忆库，把上述模块串成一条可审计的全栈管线。

## 三、已验证快照

本文档所指向的不可变 full-release 证据是 GitHub Actions [run 34669383636](https://github.com/laubeing-droid/legal-math-modeling/actions/runs/34669383636)（attempt 1），subject commit `013aadbf289b6f331f625b2aeacdba591fae0a0b`，tree `52add31192dbfd0e3c093bca5c2a6b754528e880`，落地报告见 [SEVEN_AXIS_LANDING_REPORT_20260911.md](docs/formal-release/SEVEN_AXIS_LANDING_REPORT_20260911.md)。该 run 单一权威发布管线全门禁通过，内容级证据：

- 证书清单含 94 个 Lean 源文件、476 个 theorem 声明；
- 全部 121 个项目模块干净构建，mathlib v4.30.0 官方云缓存预编译产物；
- 七轴审计记录 206 个已编译声明，对 18 个必需根类型做编译期断言；全部记录在案定理仅报告 `propext`、`Classical.choice`、`Quot.sound`（无 `sorryAx`、无 `native_decide`）；
- 类型化观察夹具在同 run 内从真实 Python 夹具字节再生，编译前 diff 干净；
- Python 门禁与三个跨仓运行时精化夹具同 run 通过；
- 证书状态 `RELEASE_PASS_PENDING_INDEPENDENT_VERIFICATION`，verifier 判定 `VERIFIED_PENDING_RELEASE_GATE` 无错误码，末门禁通过。

更早快照（run `33946211096`，见 [FINAL_FORMAL_RELEASE_REPORT.md](docs/formal-release/FINAL_FORMAL_RELEASE_REPORT.md)）为其自身主体的封闭历史记录。末门禁结果只关闭该 run 的发布管线，不认证后续提交。GitHub 产物保留期有限，run URL 是证据位置而非永久归档。

## 四、建模范围

- 11 类型 v1 兼容 schema 与 48 类型分层 v2 注册表；
- 四种道义模态：义务、禁止、许可、构成性；
- 有界的合同违约、事实自认、许可、优先级、翻译、证书与运行时精化契约；
- ULM01–ULM16 Lean 理论与显式 axiom 审计入口；
- 七轴定输入业务根，将两个真实文件的完整类型化观察绑定到已证数值根（`JurisLean.BusinessRoot.SevenAxis`）；
- Python 检查器、发布证书生成器、受控变异夹具与跨仓回执核验；
- 载有公式的[论文语料](paper/README.md)。

## 五、证据边界

证据按层分离：

1. Lean 源码与 CI 精化只确立被点名的形式命题；
2. axiom 审计输出披露依赖关系，其本身不是证明；
3. Python 测试、变异检查与运行时回执只确立其夹具范围内的有界工程行为；
4. 证书与独立 verifier 把上述工件绑定到唯一 subject commit 与 tree；
5. 法律权威性、来源完整性、经验有效性与真实案件结论的正确性，除非另行举证，均在形式证书之外。

未知、跳过、超时、不可用、不匹配或过时的证据一律 fail-closed。

## 六、本地核验

本地只允许运行 Python 与静态守卫：

```bash
python -m pytest -q -p no:cacheprovider
python scripts/scan_lean_guards.py --all-tracked --report work/lean-guard-report.json
```

九本台账由脚本**生成**，手改无法与所描述的来源漂移。改动 Lean 源或台账后按序再生并重跑 pytest：

```bash
python scripts/ci/generate_t_coverage_ledger.py            # T 谱载体与强度分级
python scripts/ci/generate_probability_audit_surface.py --write  # 统计线 axiom 审计面
python scripts/ci/check_import_reachability.py --write     # 根可达性块 + FullMath 聚合
python scripts/ci/generate_structure_and_volume_reports.py  # 内核复用 + 体量台账
python scripts/ci/generate_theorem_manifest.py              # 范围计数 + 摘要 + subject_binding
python scripts/ci/generate_theorem_manifest.py --require-bound   # 仅在已提交树上通过
python scripts/ci/generate_trivial_proof_census.py           # 包内每条定理如何闭合
python scripts/ci/generate_gap_status.py --write              # 十缺口闭合状态
python scripts/ci/generate_declaration_shape_report.py       # 仅别名/无绑定器声明分类
python scripts/ci/build_statement_duplication_census.py --write  # 逐字陈述重叠
python scripts/ci/build_ci_run_index.py                     # 引用 CI run id → Actions 元数据
python scripts/ci/build_ci_run_index.py --quotes-only       # 仅刷新引用位置，无网络
```

该序列是否真能复现已提交台账，本身也被检查（在一次性干净克隆里执行——行尾与 subject 绑定的差异只在全新 checkout 才显形）：

```bash
python scripts/ci/rehearse_regeneration.py            # 再生必须复现 HEAD
python scripts/ci/rehearse_regeneration.py --with-tests
```

Lean、Elan、Lake 不允许在本地运行；GitHub Actions 是唯一 Lean 权威：

```bash
gh workflow run lean-build.yml --ref <commit-or-branch> -f mode=full-release
```

不要只凭 workflow 绿就推断成功——读同一 `head_sha` 的证书 subject 与状态、verifier 判定、axiom 输出、claim 审计、变异报告、运行时回执与末门禁结果。

## 七、文档索引

- [文档总索引](docs/INDEX.md)
- [不可变发布证据](docs/formal-release/FINAL_FORMAL_RELEASE_REPORT.md) · [发布协议](docs/formal-release/FORMAL_RELEASE_REPORT.md)
- [允许声称](docs/formal-release/ALLOWED_CLAIMS.md) · [禁止声称](docs/formal-release/FORBIDDEN_CLAIMS.md)
- [规范 schema](docs/spec/canonical_legal_schema.md) · [DDL 最小内核](docs/spec/ddl_minimal_core.md) · [Horn→AAF 契约](docs/spec/horn_to_aaf_contract.md) · [证书检查器边界](docs/spec/certificate_checker_boundary.md)
- [公开/私有边界](docs/disclosure/PUBLIC_PRIVATE_BOUNDARY.md)

## 八、仓库结构

```text
docs/          现行文档、发布证据与有界规格
paper/         重写后的载公式论文稿与 LaTeX 源
proofs/        Lean 源码与工程证明工件
runtime/       机器可读精化夹具
scripts/       审计、证书、变异与 CI 助手
tests/         Python 测试
theory/        可执行 schema 与语义模块
verification/  核验助手
reports/       归档的生成报表，非现行权威
```

仓库以 [CC BY 4.0](LICENSE) 许可。引用请注明确切 commit，见 [CITATION.cff](CITATION.cff)。

## 九、参与共建

欢迎 Issue / PR：法域规则对齐、证明缺口认领、文档勘误。请先读[统一理论入口](docs/UNIFIED_THEORY.md)。

也可以把这段话直接复制给你的 AI 智能体：

> 请帮我参与开源项目 https://github.com/laubeing-droid/legal-math-modeling 的共建。先拉取仓库阅读 AGENTS.md 与 docs/UNIFIED_THEORY.md，按台账认领一个未闭合证明或补一部法域的规则对齐，向我确认后按仓库规范完成、跑通全部核验并提交 PR。
