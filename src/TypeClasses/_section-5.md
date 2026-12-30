## 局部实例 {#local-instances}

类型类是使用 Lean 中的属性（Attribute）来实现的。因此，你可以使用 `local` 修饰符表明它们只对当前 `section` 或 `namespace` 关闭之前或当前文件结束之前有效。

```lean
structure Point where
  x : Nat
  y : Nat

section

local instance : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

end -- instance `Add Point` is not active anymore

/--
error: failed to synthesize
  HAdd Point Point ?m.5

Hint: Additional diagnostic information may be available using
the `set_option diagnostics true` command.
-/
#guard_msgs in
def triple (p : Point) :=
  p + p + p
```

你也可使用 `attribute` 命令暂时禁用一个实例，直至当前的 `section` 或 `namespace` 关闭，或直到当前文件的结尾。

```lean
structure Point where
  x : Nat
  y : Nat

instance addPoint : Add Point where
  add a b := { x := a.x + b.x, y := a.y + b.y }

def double (p : Point) :=
  p + p

attribute [-instance] addPoint

/--
error: failed to synthesize
  HAdd Point Point ?m.5

Hint: Additional diagnostic information may be available using
the `set_option diagnostics true` command.
-/
#guard_msgs in
def triple (p : Point) :=
  p + p + p  -- Error: failed to synthesize instance
```

我们建议你只使用此命令来诊断问题。
