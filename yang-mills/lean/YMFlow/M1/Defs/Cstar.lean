module

public import YMFlow.M1.Defs.GaussPoly

/-!
# The rate `c_*` (Definition 8.6)

the working note for M1, Definition 8.6: "`c_* := min{1, c', c''}`, where `c'` is the constant `c` of
Statement 4.17 with `l = 1` and `ν = 1` for the fixed construction, and `c''` is the constant `c` of
Statement 8.5 with `d = 4` and `ν = 1`."

The constants `c'`, `c''` are given by statements, so `c_*` cannot be defined without choosing them.
The carrier is the predicate `IsCstar p cstar`: there are `c'`, `c'' > 0` for which the conclusions of
Statements 4.17 (`ScalingConst`) and 8.5 (`ManyStepsConst`) hold, and `cstar = min 1 (min c' c'')`.
The statements which use `c_*` quantify over every `cstar` with `IsCstar`; the note's proofs use only
these properties.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ}

/-- `Σ_{e_1..e_l} exp(ν max_i |e_i|) |F(e_1,…,e_l)|`, the weighted sum of Statement 4.17, in `ℝ≥0∞`. -/
def Form.onorm (ν : ℝ) {l : ℕ} (F : Form N l) : ℝ≥0∞ :=
  ∑' es : Fin l → Link ℤ, ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖F es‖₊ : ℝ≥0∞)

/-- `J^*_{m,j}F(f_1,…,f_l) = Σ_{e_1..e_l} F(e_1,…,e_l) Π_s J_{m,j}(e_s, f_s)`, the coefficients of
`F(J_{m,j}B_1, …, J_{m,j}B_l)` (Statement 4.17). -/
def Form.pullJ (p : BlockParams) (m j : ℕ) {l : ℕ} (F : Form N l) : Form N l := fun fs =>
  ∑' es : Fin l → Link ℤ, (∏ s, Jmulti p m j (es s) (fs s)) • F es

/-- The conclusion of Statement 4.17 for `l`, `ν` with the rate `c`: there are `ν' > 0` and `C` such
that for all `m, j` and every form `F` of degree `l` which vanishes on gradients with weighted sum at
most one, `|J^*F(f_1..f_l)| ≤ C b^{-jl}` and `Σ exp(ν' max|f_i|) |J^*F| ≤ C e^{-cj}`; and the series
`Σ_{e_1..e_l} F(e_1..e_l) Π_s J_{m,j}(e_s, f_s)` of the coefficients of `J^*F` (`Form.pullJ`, a `tsum`)
converges absolutely for every form `F` with a finite weighted sum, so that the bounds are about the
sums and not about default values (absolute convergence inside
`ScalingConst`). -/
def ScalingConst (N : ℕ) (p : BlockParams) (l : ℕ) (ν c : ℝ) : Prop :=
  ∃ ν' C : ℝ, 0 < ν' ∧ ∀ (m j : ℕ) (F : Form N l),
    (F.onorm ν ≠ ⊤ → ∀ fs : Fin l → Link ℤ,
      Summable fun es : Fin l → Link ℤ => ‖(∏ s, Jmulti p m j (es s) (fs s)) • F es‖) ∧
    (F.VanishesOnGrad → F.onorm ν ≤ 1 →
      (∀ fs, ‖F.pullJ p m j fs‖ ≤ C * ((p.b : ℝ)⁻¹) ^ (j * l)) ∧
        (F.pullJ p m j).onorm ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * j))))

/-- `‖P - P(0)‖°_ν`: the norm without the constant term. -/
def Poly.wnormNC {d : ℕ} (ν : ℝ) (P : Poly N d) : ℝ≥0∞ :=
  ∑ l ∈ Finset.Ico 1 (d + 1), ∑' es : Fin l → Link ℤ,
    ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞)

/-- The conclusion of Statement 8.5 for `d`, `ν` with the rate `c`: there are `ν' > 0` and `C` such that
for all `m', i` and every polynomial `P` of degree at most `d` with `‖P‖°_ν ≤ 1` which vanishes on
gradients, `𝒥_{m',i}P` is (on the fields of polynomial growth) a polynomial `Q` of degree at most `d`
which vanishes on gradients, with `|Q(0)| ≤ C`, `‖Q - Q(0)‖°_{ν'} ≤ C e^{-ci}`, and
`𝒥_{m'+i,i'} Q = 𝒥_{m',i+i'} P`. -/
def ManyStepsConst (N : ℕ) (p : BlockParams) (d : ℕ) (ν c : ℝ) : Prop :=
  ∃ ν' C : ℝ, 0 < ν' ∧ ∀ (m' i : ℕ) (P : Poly N d), P.wnorm ν ≤ 1 → P.VanishesOnGrad →
    ∃ Q : Poly N d, Q.VanishesOnGrad ∧
      (∀ B : Field ℤ (Lie N), GrowsPoly B → Jexp p m' i P B = Q.eval B) ∧
      |Q.const| ≤ C ∧ Q.wnormNC ν' ≤ ENNReal.ofReal (C * Real.exp (-(c * i))) ∧
      ∀ (i' : ℕ) (B : Field ℤ (Lie N)), GrowsPoly B → Jexp p (m' + i) i' Q B = Jexp p m' (i + i') P B

/-- `cstar` is a value of `c_* = min{1, c', c''}` (note, Definition 8.6) for the block parameters of the
construction. -/
def IsCstar (N : ℕ) (p : BlockParams) (cstar : ℝ) : Prop :=
  ∃ c' c'' : ℝ, 0 < c' ∧ 0 < c'' ∧ ScalingConst N p 1 1 c' ∧ ManyStepsConst N p 4 1 c'' ∧
    cstar = min 1 (min c' c'')

/-- A value of `c_*` lies in `(0, 1]`. -/
theorem IsCstar.mem_Ioc {p : BlockParams} {cstar : ℝ} (h : IsCstar N p cstar) :
    0 < cstar ∧ cstar ≤ 1 := by
  obtain ⟨c', c'', h1, h2, -, -, rfl⟩ := h
  exact ⟨lt_min one_pos (lt_min h1 h2), min_le_left _ _⟩

/-- **`c_*` exists** as soon as Statements 4.17 (with `l = 1`, `ν = 1`) and 8.5 (with `d = 4`, `ν = 1`)
provide positive rates: `min{1, c', c''}` is a value. -/
theorem isCstar_exists {p : BlockParams} (scaling : ∃ c : ℝ, 0 < c ∧ ScalingConst N p 1 1 c)
    (many : ∃ c : ℝ, 0 < c ∧ ManyStepsConst N p 4 1 c) : ∃ cstar : ℝ, IsCstar N p cstar := by
  obtain ⟨c', hc', hscale⟩ := scaling
  obtain ⟨c'', hc'', hmany⟩ := many
  exact ⟨min 1 (min c' c''), c', c'', hc', hc'', hscale, hmany, rfl⟩

end YMFlow
