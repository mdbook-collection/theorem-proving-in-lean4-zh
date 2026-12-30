# Lean 4 定理证明（mdBook 版）

本仓库为《Lean 4 定理证明》（*Theorem Proving in Lean 4* 中文版）的 **mdBook** 格式转换版本。

## 原作与译本归属

- **原书**：*Theorem Proving in Lean 4* — Jeremy Avigad, Leonardo de Moura, Soonho Kong, Sebastian Ullrich（及 Lean 社区贡献者）
- **原书仓库**：https://github.com/leanprover/theorem_proving_in_lean4
- **中文译本仓库**：https://github.com/Lean-zh/tp-lean-zh（Lean-zh 社区翻译与维护）
- **开源协议**：Apache License, Version 2.0 — 详见 [LICENSE](LICENSE)

## 修改说明

本版沿用已有译稿，改用 mdBook 的目录、章节引用和提示框，并根据上游译稿（`2e4ec82`）补入原转换中遗漏的示例。后续可使用 `verso2mdbook` 从上游源码生成。

## 本地预览与构建

```bash
mdbook serve --dest-dir "$(mktemp -d)"
```
