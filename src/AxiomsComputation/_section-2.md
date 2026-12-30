## 命题外延性 {#propositional-extensionality}

命题外延性公理如下：

```lean
namespace Hidden
------
axiom propext {a b : Prop} : (a ↔ b) → a = b
------
end Hidden
```

它断言当两个命题互相蕴含时，二者实质相等。这与集合论的解释一致， 即对于某个特定的元素 \\(\\ast\\)，其中任何元素 `a : Prop` 要么为空集， 要么是单元素集 \\(\\{\\ast\\}\\)。此公理具有这样的效果，即等价的命题可以在任何语境中彼此替换：

```lean
variable (a b c d e : Prop)

theorem thm₁ (h : a ↔ b) : (c ∧ a ∧ d → e) ↔ (c ∧ b ∧ d → e) :=
  propext h ▸ Iff.refl _

theorem thm₂ (p : Prop → Prop) (h : a ↔ b) (h₁ : p a) : p b :=
  propext h ▸ h₁
```
