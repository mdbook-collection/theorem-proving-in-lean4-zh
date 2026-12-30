## 使用类型类的强制转换 {#coercions-using-type-classes}

Lean 允许我们声明三种强制转换：

- 从一个类型族到另一个类型族
- 从一个类型族到 Sort 类
- 从一个类型族到函数类型类

第一种强制转换允许我们将源族成员的任何元素视为目标族相应成员的元素。 第二种强制转换允许我们将源族成员的任何元素视为类型。 第三种强制转换允许我们将源族的任何元素视为函数。让我们依次考虑这些。

在 Lean 中，强制转换是在类型类解析框架之上实现的。 我们通过声明 `Coe α β` 的实例来定义从 `α` 到 `β` 的强制转换。 例如，我们可以定义从 `Bool` 到 `Prop` 的强制转换如下：

```lean
instance : Coe Bool Prop where
  coe b := b = true
```

这使我们能够在 `if`-`then`-`else` 表达式中使用布尔项：

```lean
#eval if true then 5 else 3

#eval if false then 5 else 3
```

我们可以使用符号 `↑` 来强制在特定位置引入强制转换。 这也有助于明确我们的意图，并绕过强制转换解析系统的限制。

```lean
def Set (α : Type u) := α → Prop
def Set.empty {α : Type u} : Set α := fun _ => False
def Set.mem (a : α) (s : Set α) : Prop := s a
def Set.singleton (a : α) : Set α := fun x => x = a
def Set.union (a b : Set α) : Set α := fun x => a x ∨ b x
notation "{ " a " }" => Set.singleton a
infix:55 " ∪ " => Set.union
def List.toSet : List α → Set α
  | []    => Set.empty
  | a::as => {a} ∪ as.toSet
instance : Coe (List α) (Set α) where
  coe a := a.toSet
------
def s : Set Nat := {1}

#check let x := ↑[2, 3]; s ∪ x -- let x := [2, 3].toSet; s ∪ x : Set Nat

#check let x := [2, 3]; s ∪ x -- let x := [2, 3]; s ∪ x.toSet : Set Nat
```

Lean 还支持使用类型类 `CoeDep` 的依赖强制转换。 例如，我们不能将任意命题强制转换为 `Bool`，只能将实现了 `Decidable` 类型类的命题进行转换。

```lean
instance (p : Prop) [Decidable p] : CoeDep Prop p Bool where
  coe := decide p
```

Lean 还会根据需要链接（非依赖）强制转换。实际上，类型类 `CoeT` 是 `Coe` 的传递闭包。

现在让我们考虑第二种强制转换。所谓 *Sort 类*，我们指的是宇宙集合 `Type u`。第二种强制转换的形式如下：

```text
    c : (x1 : A1) → ... → (xn : An) → F x1 ... xn → Type u

```

其中 `F` 是如上所述的类型族。这允许我们在 `t` 的类型为 `F a₁ ... aₙ` 时写出 `s : t`。 换句话说，强制转换允许我们将 `F a₁ ... aₙ` 的元素视为类型。 这在定义代数结构时非常有用，其中一个组件（结构的载体）是一个 `Type`。 例如，我们可以如下定义一个半群：

```lean
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc (a b c : carrier) : mul (mul a b) c = mul a (mul b c)

instance (S : Semigroup) : Mul S.carrier where
  mul a b := S.mul a b
```

所谓 *函数类型类*，我们指的是 Pi 类型 `(z : B) → C` 的集合。 第三种强制转换的形式如下：

```text
    c : (x₁ : A₁) → ... → (xₙ : Aₙ) → (y : F x₁ ... xₙ) → (z : B) → C

```

```lean
structure Semigroup where
  carrier : Type u
  mul : carrier → carrier → carrier
  mul_assoc (a b c : carrier) : mul (mul a b) c = mul a (mul b c)
instance (S : Semigroup) : Mul S.carrier where
  mul a b := S.mul a b
instance : CoeSort Semigroup (Type u) where
  coe s := s.carrier
structure Morphism (S1 S2 : Semigroup) where
  mor : S1 → S2
  resp_mul : ∀ a b : S1, mor (a * b) = (mor a) * (mor b)
------
instance (S1 S2 : Semigroup) :
    CoeFun (Morphism S1 S2) (fun _ => S1 → S2) where
  coe m := m.mor

theorem resp_mul {S1 S2 : Semigroup} (f : Morphism S1 S2) (a b : S1)
        : f (a * b) = f a * f b :=
  f.resp_mul a b

example (S1 S2 : Semigroup) (f : Morphism S1 S2) (a : S1) :
      f (a * a * a) = f a * f a * f a :=
  calc f (a * a * a)
    _ = f (a * a) * f a := by rw [resp_mul f]
    _ = f a * f a * f a := by rw [resp_mul f]
```

有了强制转换，我们就可以写出 `f (a * a * a)` 而不是 `f.mor (a * a * a)`。 当在需要函数的地方使用 `Morphism` `f` 时，Lean 会插入强制转换。 与 `CoeSort` 类似，我们还有另一个类 `CoeFun` 用于此类强制转换。 参数 `γ` 用于指定我们要强制转换到的函数类型。该类型可能取决于我们要强制转换的类型。
