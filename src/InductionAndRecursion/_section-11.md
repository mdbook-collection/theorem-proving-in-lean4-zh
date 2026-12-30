## 练习 {#induction-and-recursion-exercises}

1. 打开一个命名空间 `Hidden` 以避免命名冲突，并使用方程编译器定义自然数上的加法、乘法和幂运算。    然后使用方程编译器推导它们的一些基本属性。

2. 类似地，使用方程编译器定义列表上的一些基本操作（如 `reverse
   ` 函数），并通过归纳法证明关于列表的定理（例如对于任何列表 `xs
   `，`reverse (reverse xs) = xs
   `）。

3. 定义你自己的函数来对自然数执行值域递归。同样，看看你是否能弄清楚如何自己定义 `WellFounded.fix`。

4. 按照 依赖模式匹配 一节中的示例，定义一个将两个向量连接起来的函数。    这很棘手；你必须定义一个辅助函数。
5. 考虑以下算术表达式类型。其思想是 `var`` ``n
   ` 是一个变量 `vₙ`，而 `const`` ``n
   ` 是值为 `n
   ` 的常数。

   ```lean
   open Expr
   ```

   -- Here `sampleExpr` represents `(v₀ * 7) + (2 * v₁)`.

   这里 `sampleExpr` 表示 `(v₀ * 7) + (2 * v₁)`。

   编写一个函数来计算这样的表达式，将每个 `var n` 计算为 `v n`。

    ```lean
    inductive Expr where
      | const : Nat → Expr
      | var : Nat → Expr
      | plus : Expr → Expr → Expr
      | times : Expr → Expr → Expr
      deriving Repr
    open Expr
    def sampleExpr : Expr :=
      plus (times (var 0) (const 7)) (times (const 2) (var 1))
    ------
    def eval (v : Nat → Nat) : Expr → Nat
      | const n     => sorry
      | var n       => v n
      | plus e₁ e₂  => sorry
      | times e₁ e₂ => sorry

    def sampleVal : Nat → Nat
      | 0 => 5
      | 1 => 6
      | _ => 0

    -- 试一试。你应该在这里得到 47。
    -- #eval eval sampleVal sampleExpr
    ```

   实现“常量融合”，这是一个将子项（如 `5 + 7`）简化为 `12` 的过程。使用辅助函数 `simpConst`，定义一个函数“fuse”：为了简化加法或乘法，首先递归地简化参数，然后应用 `simpConst` 尝试简化结果。

    ```lean
    inductive Expr where
      | const : Nat → Expr
      | var : Nat → Expr
      | plus : Expr → Expr → Expr
      | times : Expr → Expr → Expr
      deriving Repr
    open Expr
    def eval (v : Nat → Nat) : Expr → Nat
      | const n     => sorry
      | var n       => v n
      | plus e₁ e₂  => sorry
      | times e₁ e₂ => sorry
    ------
    def simpConst : Expr → Expr
      | plus (const n₁) (const n₂)  => const (n₁ + n₂)
      | times (const n₁) (const n₂) => const (n₁ * n₂)
      | e                           => e

    def fuse : Expr → Expr := sorry

    theorem simpConst_eq (v : Nat → Nat)
            : ∀ e : Expr, eval v (simpConst e) = eval v e :=
      sorry

    theorem fuse_eq (v : Nat → Nat)
            : ∀ e : Expr, eval v (fuse e) = eval v e :=
      sorry
    ```

   最后两个定理表明这些定义保留了值。
