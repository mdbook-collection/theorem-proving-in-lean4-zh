## 定义自然数 {#defining-the-natural-numbers}

到目前为止，我们所看到的归纳定义的类型都是“平坦的”：构造子打包数据并将其插入到一个类型中，而相应的递归器则解压数据并对其进行操作。 当构造子作用于被定义的类型中的元素时，事情就变得更加有趣了。一个典型的例子是自然数 `Nat` 类型：

```lean
namespace Hidden
------
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
-------
end Hidden
```

有两个构造子，我们从 `zero : Nat` 开始；它不需要参数，所以我们一开始就有了它。相反，构造子 `succ` 只能应用于先前构造的 `Nat`。 将其应用于 `zero`，得到 `succ zero : Nat`。再次应用它可以得到 `succ (succ zero) : Nat`，依此类推。 直观地说，`Nat` 是具有这些构造子的“最小”类型，这意味着它是通过从 `zero` 开始并重复应用 `succ` 这样无穷无尽地（并且自由地）生成的。

和以前一样，`Nat` 的递归器被设计用来定义一个从 `Nat` 到任何域的依赖函数 `f`，也就是一个 `(n : Nat) → motive n` 的元素 `f`， 其中 `motive : Nat → Sort u`。它必须处理两种情况：一种是输入为 `zero` 的情况，另一种是输入为 `succ n` 的情况，其中 `n : Nat`。 在第一种情况下，我们只需指定一个适当类型的目标值，就像以前一样。但是在第二种情况下，递归器可以假设在 `n` 处的 `f` 的值已经被计算过了。 因此，递归器的下一个参数是以 `n` 和 `f n` 来指定 `f (succ n)` 的值。如果检查递归器的类型，你会得到：

```lean
Nat.rec.{u} :
  {motive : Nat → Sort u} →
  (zero : motive Nat.zero) →
  (succ : (n : Nat) → motive n → motive (Nat.succ n)) →
  (t : Nat) → motive t
```

隐参数 `motive`，是被定义的函数的陪域。在类型论中，通常说 `motive` 是消去/递归的 *目的* ，因为它描述了我们希望构建的对象类型。 接下来的两个参数指定了如何计算零和后继的情况，如上所述。它们也被称为 *小前提*。 最后，`t : Nat` 是函数的输入。它也被称为 *大前提*。

`Nat.recOn` 与 `Nat.rec` 类似，但大前提发生在小前提之前。

```lean
Nat.recOn.{u} :
  {motive : Nat → Sort u} →
  (t : Nat) →
  (zero : motive Nat.zero) →
  (succ : ((n : Nat) → motive n → motive (Nat.succ n))) →
  motive t
```

例如，考虑自然数上的加法函数 `add m n`。固定 `m`，我们可以通过递归来定义 `n` 的加法。在基本情况下，我们将 `add m zero` 设为 `m`。 在后续步骤中，假设 `add m n` 的值已经确定，我们将 `add m (succ n)` 定义为 `succ (add m n)`。

```lean
namespace Hidden
------
inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
deriving Repr

def add (m n : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ n => Nat.succ (add m n)

open Nat

#eval add (succ (succ zero)) (succ zero)
-------
end Hidden
```

将这些定义放入一个命名空间 `Nat` 是很有用的。然后我们可以继续在这个命名空间中定义熟悉的符号。现在加法的两个定义方程是定义上成立的：

```lean
namespace Hidden
inductive Nat where
 | zero : Nat
 | succ : Nat → Nat
deriving Repr
------
namespace Nat

def add (m n : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ n => Nat.succ (add m n)

instance : Add Nat where
  add := add

theorem add_zero (m : Nat) : m + zero = m := rfl
theorem add_succ (m n : Nat) : m + succ n = succ (m + n) := rfl

end Nat
-------
end Hidden
```

我们将在 类型类 一章中解释 `instance` 命令如何工作。在下面的例子中，我们将使用 Lean 自己的自然数版本。

然而，证明像 `0 + n = n` 这样的事实，需要用归纳法证明。如上所述，归纳原则只是递归原则的一个特例，其中陪域 `motive n` 是 `Prop` 的一个元素。 它代表了熟悉的归纳证明模式：要证明 `∀ n, motive n`，首先要证明 `motive 0`，然后对于任意的 `n`，假设 `ih : motive n` 并证明 `motive (n + 1)`。

```lean
namespace Hidden
------
open Nat

theorem zero_add (n : Nat) : 0 + n = n :=
  Nat.recOn (motive := fun x => 0 + x = x)
   n
   (show 0 + 0 = 0 from rfl)
   (fun (n : Nat) (ih : 0 + n = n) =>
    show 0 + (n + 1) = n + 1 from
    calc 0 + (n + 1)
      _ = (0 + n) + 1 := rfl
      _ = n + 1       := by rw [ih])
-------
end Hidden
```

请注意，当 `Nat.recOn` 在证明中使用时，它实际上是变相的归纳原则。`rw` 和 `simp` 策略在这样的证明中往往非常有效。 在这种情况下，证明可以化简成：

```lean
namespace Hidden
------
open Nat

theorem zero_add (n : Nat) : 0 + n = n :=
  Nat.recOn (motive := fun x => 0 + x = x) n
    rfl
    (fun n ih => by simp [ih])
-------
end Hidden
```

另一个例子，让我们证明加法结合律，`∀ m n k, m + n + k = m + (n + k)`。 （我们定义的符号 `+` 是向左结合的，所以 `m + n + k` 实际上是 `(m + n) + k`。） 最难的部分是确定在哪个变量上做归纳。由于加法是由第二个参数的递归定义的，`k` 是一个很好的猜测，一旦我们做出这个选择，证明几乎是顺理成章的：

```lean
namespace Hidden
------
open Nat
theorem add_assoc (m n k : Nat) : m + n + k = m + (n + k) :=
  Nat.recOn (motive := fun k => m + n + k = m + (n + k)) k
    (show m + n + 0 = m + (n + 0) from rfl)
    (fun k (ih : m + n + k = m + (n + k)) =>
      show m + n + (k + 1) = m + (n + (k + 1)) from
      calc m + n + (k + 1)
        _ = (m + n + k) + 1   := rfl
        _ = (m + (n + k)) + 1 := by rw [ih]
        _ = m + ((n + k) + 1) := rfl
        _ = m + (n + (k + 1)) := rfl)
-------
end Hidden
```

你又可以化简证明：

```lean
open Nat
theorem add_assoc (m n k : Nat) : m + n + k = m + (n + k) :=
  Nat.recOn (motive := fun k => m + n + k = m + (n + k)) k
    rfl
    (fun k ih => by simp [add_succ (m + n) k, ih]; rfl)
```

假设我们试图证明加法交换律。选择第二个参数做归纳法，我们可以这样开始：

```lean
open Nat
theorem add_comm (m n : Nat) : m + n = n + m :=
  Nat.recOn (motive := fun x => m + x = x + m) n
   (show m + 0 = 0 + m by rw [Nat.zero_add, Nat.add_zero])
   (fun (n : Nat) (ih : m + n = n + m) =>
    show m + succ n = succ n + m from
    calc m + succ n
      _ = succ (m + n) := rfl
      _ = succ (n + m) := by rw [ih]
      _ = succ n + m   := sorry)
```

在这一点上，我们看到我们需要另一个事实，即 `succ (n + m)`` = ``succ n + m`。 你可以通过对 `m` 的归纳来证明这一点：

```lean
open Nat

theorem succ_add (n m : Nat) : succ n + m = succ (n + m) :=
  Nat.recOn (motive := fun x => succ n + x = succ (n + x)) m
    (show succ n + 0 = succ (n + 0) from rfl)
    (fun (m : Nat) (ih : succ n + m = succ (n + m)) =>
     show succ n + succ m = succ (n + succ m) from
     calc succ n + succ m
       _ = succ (succ n + m)   := rfl
       _ = succ (succ (n + m)) := by rw [ih]
       _ = succ (n + succ m)   := rfl)
```

然后你可以用 `succ_add` 代替前面证明中的 `sorry`。然而，证明可以再次压缩：

```lean
namespace Hidden
inductive Nat where
 | zero : Nat
 | succ : Nat → Nat
deriving Repr

def add (m n : Nat) : Nat :=
  match n with
  | Nat.zero   => m
  | Nat.succ n => Nat.succ (add m n)

instance : Add Nat where
  add := add

namespace Nat
theorem add_zero (m : Nat) : m + zero = m := rfl

theorem add_succ (m n : Nat) : m + succ n = succ (m + n) := rfl

theorem zero_add (n : Nat) : zero + n = n :=
  Nat.recOn (motive := fun x => zero + x = x) n
    rfl
    (fun n ih => by simpa [add_zero, add_succ])

end Nat
------
open Nat
theorem succ_add (n m : Nat) : succ n + m = succ (n + m) :=
  Nat.recOn (motive := fun x => succ n + x = succ (n + x)) m
    rfl
    (fun m ih => by simpa [add_succ (succ n)])

theorem add_comm (m n : Nat) : m + n = n + m :=
  Nat.recOn (motive := fun x => m + x = x + m) n
    (by simp [add_zero, zero_add])
    (fun m ih => by simp_all [succ_add, add_succ])
-------
end Hidden
```
