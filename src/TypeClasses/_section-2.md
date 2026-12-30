## 数值 {#numerals}

数值在 Lean 中是多态的。你可以用一个数值（例如 `2`）来表示任何实现了类型类 `OfNat` 的类型中的一个元素。

```lean
structure Rational where
  num : Int
  den : Nat
  inv : den ≠ 0

instance : OfNat Rational n where
  ofNat := { num := n, den := 1, inv := by decide }

instance : ToString Rational where
  toString r := s!"{r.num}/{r.den}"

#eval (2 : Rational) -- 2/1

#check (2 : Rational) -- 2 : Rational

#check (2 : Nat)      -- 2 : Nat
```

原始自然数 *不是* 多态的。

`OfNat` 实例对数值进行了参数化，因此你可以定义特定数字的实例。 第二个参数通常是变量，如上例所示，或者是一个 *原始* 自然数。

```lean
class Monoid (α : Type u) where
  unit : α
  op   : α → α → α

instance [s : Monoid α] : OfNat α (nat_lit 1) where
  ofNat := s.unit

def getUnit [Monoid α] : α :=
  1
```
