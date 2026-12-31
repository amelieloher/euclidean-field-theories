module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Laplace.Laplace02
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc04

/-!
# YMFlow.Lib.Misc.Misc05

Library subject `Misc`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CriticalField.Basic`
- `YMFlow.M2.Proofs.CriticalField.Taylor`
- `YMFlow.M2.Proofs.FormalZ.Alg`
- `YMFlow.M2.Proofs.HeatOps.Basic`
- `YMFlow.M2.Proofs.Image.Basic`
- `YMFlow.M2.Proofs.LiftAll.Bound`
- `YMFlow.M2.Proofs.LocalCoeff.Jet`
- `YMFlow.M2.Proofs.Localisation.Vanish`
- `YMFlow.M2.Proofs.QuadEven.Moment`
- `YMFlow.M2.Proofs.ThirdStep.Arith`
- `YMFlow.M2.Proofs.Covariant.Kernel`
- `YMFlow.M2.Proofs.GraphsTorus.Decay`
- `YMFlow.M2.Proofs.GraphsTorus.Norms`
- `YMFlow.M2.Proofs.HSForm.Connect`
- `YMFlow.M2.Proofs.HeatOps.Join`
- `YMFlow.M2.Proofs.PertConv.Comp`
- `YMFlow.M2.Proofs.QuadEven.Grad`
- `YMFlow.M2.Proofs.Covariant.Texp`
- `YMFlow.M2.Proofs.FlowSeries.Limit`
- `YMFlow.M2.Proofs.FormalZ.Norm1`
- `YMFlow.M2.Proofs.HSForm.Frame`
- `YMFlow.M2.Proofs.Localisation.PartI`
- `YMFlow.M2.Proofs.Covariant.Mag`
- `YMFlow.M2.Proofs.GraphsTorus.Lin`
- `YMFlow.M2.Proofs.Localisation.PartII`
- `YMFlow.M2.Proofs.Completion.Symm`
- `YMFlow.M2.Proofs.Covariant.Prod`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

theorem rho_one (hN : 0 < N) : rho (1 : SU N) = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [rho, Matrix.trace_one, hN']

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Topology
open Filter Asymptotics Set
open YMFlow

theorem taylorCoeff_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) : taylorCoeff n f = taylorCoeff n g := by
  unfold taylorCoeff; rw [h.iteratedDeriv_eq n]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

theorem sym_zero {d : ℕ} : MKern.sym (0 : MKern Fi Co N d) = 0 := by
  funext s; simp [MKern.sym]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem one_le_ofReal_exp {r : ℝ} (hr : 0 ≤ r) (n : ℕ) : 1 ≤ ENNReal.ofReal (Real.exp (r * n)) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hr (Nat.cast_nonneg n)))

theorem ofReal_exp_add (a b : ℝ) :
    ENNReal.ofReal (Real.exp (a + b)) = ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos a).le]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

/-- `M_{s,a}`: the link `(z,1)` carries `E(s z₀ - a)`, the other links `1`. -/
def magA (X : Lie N) (s a : ℝ) : Field ℤ (SU N) := fun e =>
  if e.2 = 1 then expSU ((s * (e.1 0 : ℝ) - a) • X) else 1

theorem magField_eq (X : Lie N) (s : ℝ) : magField X s = magA X s 0 := by
  funext e
  simp [magField, magA]

theorem unit_apply_ne {i k : Dir} (h : k ≠ i) : (YMFlow.unit i : Pt ℤ) k = 0 := by
  simp [YMFlow.unit, h]

theorem unit_apply_self (i : Dir) : (YMFlow.unit i : Pt ℤ) i = 1 := by
  simp [YMFlow.unit]

theorem translate_magField (X : Lie N) (s : ℝ) (u : Pt ℤ) :
    translate u (magField X s) = magA X s (-(s * (u 0 : ℝ))) := by
  funext e
  simp only [translate, magField, magA, Pi.add_apply, Int.cast_add]
  split_ifs
  · congr 2; ring
  · rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Matrix

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Finset Filter Topology
open scoped ContDiff

theorem tc_const (c : ℝ) (j : ℕ) : taylorCoeff j (fun _ => c) = if j = 0 then c else 0 := by
  unfold taylorCoeff
  rcases j with _ | j
  · simp
  · simp [iteratedDeriv_const]

theorem tc_pow_id (p j : ℕ) : taylorCoeff j (fun s : ℝ => s ^ p) = if j = p then 1 else 0 := by
  unfold taylorCoeff
  rw [iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The support `X + x` of the term `t = (x, X)`. -/
abbrev supp (t : Pt ℤ × Finset (Link ℤ)) : Finset (Link ℤ) := shiftLinks t.1 t.2

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {β : ℝ} (R : WeaklyLocal N β)

/-- A term is a function of the links of its support. -/
theorem term_congr (t : Pt ℤ × Finset (Link ℤ)) {A A' : Field ℤ (Lie N)}
    (h : ∀ f ∈ supp t, A f = A' f) : R.term t A = R.term t A' := by
  unfold WeaklyLocal.term wlTerm
  apply R.dep t.2
  intro e he
  simp only [translate, expField, Pi.smul_apply]
  rw [h]
  exact Finset.mem_image_of_mem _ he

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2.QuadEven
variable {N : ℕ}

/-- `(1 + d)² ≤ 2 (1 + 2/ν²) e^{ν d}` for `d ≥ 0`. -/
lemma sq_le_exp {ν : ℝ} (hν : 0 < ν) {d : ℝ} (hd : 0 ≤ d) :
    (1 + d) ^ 2 ≤ 2 * (1 + 2 / ν ^ 2) * Real.exp (ν * d) := by
  have hνd : 0 ≤ ν * d := by positivity
  have h1 : 1 ≤ Real.exp (ν * d) := Real.one_le_exp hνd
  have h2 := Real.quadratic_le_exp_of_nonneg hνd
  have hν2 : 0 < ν ^ 2 := by positivity
  have h3 : d ^ 2 ≤ 2 * Real.exp (ν * d) / ν ^ 2 := by
    rw [le_div_iff₀ hν2]
    nlinarith
  have h4 : 2 * (1 + 2 / ν ^ 2) * Real.exp (ν * d) =
      2 * Real.exp (ν * d) + 2 * (2 * Real.exp (ν * d) / ν ^ 2) := by
    field_simp
  rw [h4]
  nlinarith [sq_nonneg (d - 1)]

/-- The diameter of a pair of links is at least their distance. -/
lemma ldist_le_tupleDiam (e e' : Link ℤ) : ldist e e' ≤ tupleDiam ![e, e'] := by
  unfold tupleDiam
  exact Finset.le_sup (f := fun st : Fin 2 × Fin 2 => ldist (![e, e'] st.1) (![e, e'] st.2))
    (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))

/-- Step 0: `‖F‖_ν < ∞` for some `ν > 0` gives a finite second moment. -/
theorem secondMoment_ne_top (F : Form N 2)
    (h : (∃ ν : ℝ, 0 < ν ∧ F.wnorm ν ≠ ⊤) ∨ secondMoment F ≠ ⊤) : secondMoment F ≠ ⊤ := by
  rcases h with ⟨ν, hν, hw⟩ | h
  · set Cν : ℝ := 2 * (1 + 2 / ν ^ 2) with hCν
    have hC0 : 0 ≤ Cν := by positivity
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Cν)) hw) ?_
    unfold secondMoment
    refine iSup_le fun e => ?_
    have hinj : Function.Injective
        (fun e' : Link ℤ => (⟨![e, e'], rfl⟩ : {es : Fin 2 → Link ℤ // es 0 = e})) := by
      intro a b hab
      have := congrArg (fun es : {es : Fin 2 → Link ℤ // es 0 = e} => es.1 1) hab
      simpa using this
    calc ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 2) * (‖F ![e, e']‖₊ : ℝ≥0∞)
        ≤ ∑' e' : Link ℤ, ENNReal.ofReal Cν * (ENNReal.ofReal
            (Real.exp (ν * tupleDiam ![e, e'])) * (‖F ![e, e']‖₊ : ℝ≥0∞)) := by
          refine ENNReal.tsum_le_tsum fun e' => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hC0]
          gcongr
          calc (1 + (ldist e e' : ℝ)) ^ 2 ≤ Cν * Real.exp (ν * ldist e e') :=
                sq_le_exp hν (Nat.cast_nonneg _)
            _ ≤ Cν * Real.exp (ν * tupleDiam ![e, e']) := by
                gcongr
                exact_mod_cast ldist_le_tupleDiam e e'
      _ = ENNReal.ofReal Cν * ∑' e' : Link ℤ, ENNReal.ofReal
            (Real.exp (ν * tupleDiam ![e, e'])) * (‖F ![e, e']‖₊ : ℝ≥0∞) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal Cν * ∑' es : {es : Fin 2 → Link ℤ // es 0 = e},
            ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞) := by
          gcongr
          exact ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun es : {es : Fin 2 → Link ℤ // es 0 = e} =>
              ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞))
      _ ≤ ENNReal.ofReal Cν * F.wnorm ν := by
          gcongr
          unfold Form.wnorm
          exact le_iSup₂_of_le (f := fun (e : Link ℤ) (i : Fin 2) =>
            ∑' es : {es : Fin 2 → Link ℤ // es i = e},
              ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) e 0 le_rfl
  · exact h

/-- Step 1: the rows of a form with a finite second moment are summable with the weight `(1 + |e - e'|)²`. -/
theorem summable_row (F : Form N 2) (hF : secondMoment F ≠ ⊤) (e : Link ℤ) :
    Summable fun e' : Link ℤ => ‖F ![e, e']‖ * (1 + (ldist e e' : ℝ)) ^ 2 := by
  have hle : ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 2) * (‖F ![e, e']‖₊ : ℝ≥0∞) ≤
      secondMoment F :=
    le_iSup (fun e : Link ℤ => ∑' e' : Link ℤ,
      ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 2) * (‖F ![e, e']‖₊ : ℝ≥0∞)) e
  refine (ENNReal.summable_toReal (ne_top_of_le_ne_top hF hle)).congr fun e' => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, coe_nnnorm,
    mul_comm]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.M2
variable {N : ℕ}

theorem log3_le_log {β : ℝ} (hβ : 3 ≤ β) : Real.log 3 ≤ Real.log β :=
  Real.log_le_log (by norm_num) hβ

/-- A constant times `L^D` is at most `L^{D'}` for one `D' ≥ D` and every `β ≥ 3`. -/
theorem absorb (K₀ D : ℝ) : ∃ D' : ℝ, D ≤ D' ∧ ∀ β : ℝ, 3 ≤ β →
    K₀ * Real.log β ^ D ≤ Real.log β ^ D' := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K₀ YMFlow.Lib.Misc.one_lt_log_three
  refine ⟨D + n, by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)], fun β hβ => ?_⟩
  have hL := YMFlow.Lib.Gaussian.one_le_log hβ
  have hL0 : 0 < Real.log β := by linarith
  rw [Real.rpow_add hL0, Real.rpow_natCast, mul_comm (Real.log β ^ D)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL0.le _)
  exact hn.le.trans (pow_le_pow_left₀ (by linarith [YMFlow.Lib.Misc.one_lt_log_three]) (log3_le_log hβ) n)

/-- `L^D ≤ C(ε) β^ε` for `β ≥ 1`. -/
theorem log_rpow_le {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 1 ≤ β → Real.log β ^ D ≤ C * β ^ ε := by
  refine ⟨((D + 1) / ε) ^ D, by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hL0 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have hδ : 0 < ε / (D + 1) := by positivity
  have h1 : Real.log β ≤ (D + 1) / ε * β ^ (ε / (D + 1)) := by
    have := Real.log_le_rpow_div hβ0.le hδ
    calc Real.log β ≤ β ^ (ε / (D + 1)) / (ε / (D + 1)) := this
      _ = _ := by field_simp
  calc Real.log β ^ D ≤ ((D + 1) / ε * β ^ (ε / (D + 1))) ^ D := Real.rpow_le_rpow hL0 h1 hD
    _ = ((D + 1) / ε) ^ D * β ^ (ε / (D + 1) * D) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hβ0.le _), ← Real.rpow_mul hβ0.le]
    _ ≤ ((D + 1) / ε) ^ D * β ^ ε := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ ?_) (by positivity)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

/-- `β^k e^{-aL²} ≤ e^{(k+w)²/(4a)} β^{-w}`. -/
theorem every_order {a : ℝ} (ha : 0 < a) (k w : ℝ) {β : ℝ} (hβ : 0 < β) :
    β ^ k * Real.exp (-(a * Real.log β ^ 2)) ≤ Real.exp ((k + w) ^ 2 / (4 * a)) * β ^ (-w) := by
  rw [Real.rpow_def_of_pos hβ, Real.rpow_def_of_pos hβ, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set L := Real.log β
  have h : (k + w) * L - a * L ^ 2 ≤ (k + w) ^ 2 / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * a * L - (k + w))]
  nlinarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow YMFlow.M2
variable {N : ℕ}
variable {ε : ℝ} {K : Construction N ε}
variable {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ} (Dt : YMFlow.M2.ContractionData K u cdec Cdec C2 C3)

theorem log_succ_le {m : ℕ} (hm : m < Dt.M) : Real.log (Dt.βs (m + 1)) ≤ Real.log (Dt.βs m) :=
  Real.log_le_log (by linarith [Dt.hyp.three_le (m + 1) hm]) (YMFlow.Lib.Laplace.beta_succ_le Dt hm)

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

/-- The kernel bound with a natural exponent. -/
def KB (K : KernelC ι ι') : Prop :=
  ∃ c C : ℝ, ∃ p : ℕ, 0 < c ∧ 0 ≤ C ∧ ∀ y y' i j,
    ‖K y y' i j‖ ≤ C * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c * pdist y y'))

theorem exp_mono {c c' d : ℝ} (h : c' ≤ c) (hd : 0 ≤ d) :
    Real.exp (-(c * d)) ≤ Real.exp (-(c' * d)) := by
  rw [Real.exp_le_exp]; nlinarith

theorem mat_tsum_apply {α : Type} {f : α → Matrix ι ι' ℂ} (hf : Summable f) (i : ι) (j : ι') :
    (∑' a, f a) i j = ∑' a, f a i j := by
  have hf' : Summable fun a => (f a : ι → ι' → ℂ) := hf
  have e1 : (∑' a, f a) i = ∑' a, (f a : ι → ι' → ℂ) i := tsum_apply hf'
  rw [e1, tsum_apply (Pi.summable.1 hf' i)]

/-- Summability on pairs: `g(u) h(v - u)`. -/
theorem summable_pair {g h : Pt ℤ → ℝ} (hg : Summable g) (hh : Summable h) (hg0 : ∀ u, 0 ≤ g u)
    (hh0 : ∀ z, 0 ≤ h z) : Summable fun p : Pt ℤ × Pt ℤ => g p.1 * h (p.2 - p.1) := by
  have h1 := Summable.mul_of_nonneg hg hh hg0 hh0
  let e : Pt ℤ × Pt ℤ ≃ Pt ℤ × Pt ℤ := (Equiv.refl _).prodShear fun u => Equiv.addLeft u
  rw [← e.summable_iff]
  refine h1.congr fun p => ?_
  simp [e, Equiv.prodShear]

/-- Summability over a product with a finite factor. -/
theorem summable_fin_ext {α β : Type} [Finite β] {f : α → ℝ} (hf : Summable f) (hf0 : ∀ a, 0 ≤ f a) :
    Summable fun x : α × β => f x.1 := by
  have := Summable.mul_of_nonneg hf (Summable.of_finite (f := fun _ : β => (1 : ℝ))) hf0
    (fun _ => zero_le_one)
  simpa using this

/-- Interchange of two sums `Σ' Σ`. -/
theorem tsum_sum_comm {α β γ δ : Type} [Fintype β] [Fintype δ] {F : α → β → γ → δ → ℂ}
    (hF : Summable fun x : (α × β) × (γ × δ) => F x.1.1 x.1.2 x.2.1 x.2.2) :
    ∑' c, ∑ d, ∑' a, ∑ b, F a b c d = ∑' a, ∑ b, ∑' c, ∑ d, F a b c d := by
  have hF' := hF.prod_symm
  have e1 : ∀ c d, ∑' a, ∑ b, F a b c d = ∑' p : α × β, F p.1 p.2 c d := by
    intro c d
    have hs : Summable fun p : α × β => F p.1 p.2 c d := hF'.prod_factor (c, d)
    rw [hs.tsum_prod' (fun a => (hs.prod_factor a))]
    simp only [tsum_fintype]
  have e2 : ∀ a b, ∑' c, ∑ d, F a b c d = ∑' q : γ × δ, F a b q.1 q.2 := by
    intro a b
    have hs : Summable fun q : γ × δ => F a b q.1 q.2 := hF.prod_factor (a, b)
    rw [hs.tsum_prod' (fun c => (hs.prod_factor c))]
    simp only [tsum_fintype]
  simp_rw [e1, e2]
  have hA : Summable fun q : γ × δ => ∑' p : α × β, F p.1 p.2 q.1 q.2 := hF'.prod
  have hB : Summable fun p : α × β => ∑' q : γ × δ, F p.1 p.2 q.1 q.2 := hF.prod
  have l1 : ∑' c, ∑ d, ∑' p : α × β, F p.1 p.2 c d = ∑' q : γ × δ, ∑' p : α × β, F p.1 p.2 q.1 q.2 := by
    rw [hA.tsum_prod' (fun c => hA.prod_factor c)]
    simp only [tsum_fintype]
  have l2 : ∑' a, ∑ b, ∑' q : γ × δ, F a b q.1 q.2 = ∑' p : α × β, ∑' q : γ × δ, F p.1 p.2 q.1 q.2 := by
    rw [hB.tsum_prod' (fun a => hB.prod_factor a)]
    simp only [tsum_fintype]
  rw [l1, l2]
  exact Summable.tsum_comm (f := fun (p : α × β) (q : γ × δ) => F p.1 p.2 q.1 q.2) hF

theorem summable_4 [Finite ι'] [Finite ι''] {G : Pt ℤ × Pt ℤ → ℝ} (hG : Summable G)
    (hG0 : ∀ p, 0 ≤ G p) : Summable fun x : (Pt ℤ × ι') × (Pt ℤ × ι'') => G (x.1.1, x.2.1) := by
  have h := summable_fin_ext (β := ι' × ι'') hG hG0
  rw [← (Equiv.prodProdProdComm (Pt ℤ) ι' (Pt ℤ) ι'').symm.summable_iff]
  exact h.congr fun x => rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2

theorem coarseZ_injective {b : ℕ} (hb : b ≠ 0) : Injective (coarseZ b) := by
  intro y y' h
  funext k
  have := congrFun h k
  simp only [coarseZ] at this
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 hb) this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co R : Type}

theorem ofReal_mul_le {a b : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (ha : a ≤ ENNReal.ofReal x)
    (hb : b ≤ ENNReal.ofReal y) : a * b ≤ ENNReal.ofReal (x * y) := by
  rw [ENNReal.ofReal_mul hx]
  exact mul_le_mul' ha hb

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open Complex
open YMFlow
variable {N : ℕ}
open scoped Matrix.Norms.L2Operator

/-- The matrices with the operator norm form a C⋆-algebra. -/
local instance instCStarMat (n : Type) [Fintype n] [DecidableEq n] :
    CStarAlgebra (Matrix n n ℂ) where

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem fin_split {p p' d : ℕ} (h : p + p' = d) (k : Fin d) :
    (∃ i, k = Fin.cast h (Fin.castAdd p' i)) ∨ ∃ i, k = Fin.cast h (Fin.natAdd p i) := by
  by_cases hk : (k : ℕ) < p
  · exact Or.inl ⟨⟨k, hk⟩, Fin.ext (by simp)⟩
  · exact Or.inr ⟨⟨k - p, by omega⟩, Fin.ext (by simp; omega)⟩

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}

theorem idK_prod_eq_zero {l : ℕ} {es fs : Fin l → Link ℤ} (h : es ≠ fs) :
    ∏ s, Kern.idK (es s) (fs s) = 0 := by
  obtain ⟨s, hs⟩ := Function.ne_iff.1 h
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Kern.idK, hs])

theorem pull_idK {l : ℕ} (F : Form N l) : YMFlow.M2.formPullK Kern.idK F = F := by
  funext fs
  show ∑' es, (∏ s, Kern.idK (es s) (fs s)) • F es = F fs
  rw [tsum_eq_single fs]
  · have : ∏ s, Kern.idK (fs s) (fs s) = 1 := Finset.prod_eq_one fun s _ => by simp [Kern.idK]
    rw [this, one_smul]
  · intro es hes
    rw [idK_prod_eq_zero hes, zero_smul]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2.QuadEven
variable {N : ℕ}

/-- The value of a coefficient is at most its norm times the norms of the arguments. -/
theorem abs_apply_le (F : Form N 2) (es : Fin 2 → Link ℤ) (X0 X1 : Lie N) :
    |F es ![X0, X1]| ≤ ‖F es‖ * (‖X0‖ * ‖X1‖) := by
  have := (F es).le_opNorm ![X0, X1]
  rw [Fin.prod_univ_two] at this
  simpa using this

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

/-- The product modulo `t³`. -/
def tprod [Fintype ι'] (P : Fin 3 → Matrix ι ι' ℂ) (Q : Fin 3 → Matrix ι' ι'' ℂ) :
    Fin 3 → Matrix ι ι'' ℂ :=
  ![P 0 * Q 0, P 0 * Q 1 + P 1 * Q 0, P 0 * Q 2 + P 1 * Q 1 + P 2 * Q 0]

/-- `exp(t x A) P` modulo `t³`. -/
def texp [Fintype ι] (x : ℂ) (A : Matrix ι ι ℂ) (P : Fin 3 → Matrix ι ι' ℂ) : Fin 3 → Matrix ι ι' ℂ :=
  ![P 0, P 1 + x • (A * P 0), P 2 + x • (A * P 1) + (x ^ 2 / 2) • (A * (A * P 0))]

theorem fin3_ext {X : Type} {f g : Fin 3 → X} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g := by
  funext n
  fin_cases n
  · exact h0
  · exact h1
  · exact h2

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}
variable (x : ℂ) (P : Fin 3 → Matrix ι ι' ℂ) (Q : Fin 3 → Matrix ι' ι'' ℂ)

theorem texp_0 [Fintype ι] (A : Matrix ι ι ℂ) : texp x A P 0 = P 0 := rfl

theorem texp_1 [Fintype ι] (A : Matrix ι ι ℂ) : texp x A P 1 = P 1 + x • (A * P 0) := rfl

theorem texp_2 [Fintype ι] (A : Matrix ι ι ℂ) : texp x A P 2 = P 2 + x • (A * P 1) + (x ^ 2 / 2) • (A * (A * P 0)) := rfl

theorem tprod_0 [Fintype ι'] : tprod P Q 0 = P 0 * Q 0 := rfl

theorem tprod_1 [Fintype ι'] : tprod P Q 1 = P 0 * Q 1 + P 1 * Q 0 := rfl

theorem tprod_2 [Fintype ι'] : tprod P Q 2 = P 0 * Q 2 + P 1 * Q 1 + P 2 * Q 0 := rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

theorem tprod_eq [Fintype ι'] (P : Fin 3 → Matrix ι ι' ℂ) (Q : Fin 3 → Matrix ι' ι'' ℂ) :
    (fun n : Fin 3 => ∑ a : Fin 3, ∑ b : Fin 3, if (a : ℕ) + b = n then P a * Q b else 0) =
      tprod P Q := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [tprod_0, tprod_1, tprod_2, Fin.sum_univ_three]

theorem texp_zero [Fintype ι] (A : Matrix ι ι ℂ) (P : Fin 3 → Matrix ι ι' ℂ) : texp 0 A P = P := by
  refine fin3_ext ?_ ?_ ?_ <;> simp [texp_0, texp_1, texp_2]

theorem texp_texp [Fintype ι] (x y : ℂ) (A : Matrix ι ι ℂ) (P : Fin 3 → Matrix ι ι' ℂ) :
    texp x A (texp y A P) = texp (x + y) A P := by
  refine fin3_ext ?_ ?_ ?_ <;>
    simp only [texp_0, texp_1, texp_2, Matrix.mul_add, Matrix.mul_smul] <;> module

theorem tprod_texp_left [Fintype ι] [Fintype ι'] (x : ℂ) (A : Matrix ι ι ℂ) (P : Fin 3 → Matrix ι ι' ℂ)
    (Q : Fin 3 → Matrix ι' ι'' ℂ) : tprod (texp x A P) Q = texp x A (tprod P Q) := by
  refine fin3_ext ?_ ?_ ?_ <;>
    simp only [texp_0, texp_1, texp_2, tprod_0, tprod_1, tprod_2, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_assoc, Matrix.mul_add] <;> module

theorem tprod_texp_right [Fintype ι] [Fintype ι'] (x : ℂ) (A : Matrix ι ι ℂ) (A' : Matrix ι' ι' ℂ)
    (P : Fin 3 → Matrix ι ι' ℂ) (hP : ∀ n, P n * A' = A * P n) (Q : Fin 3 → Matrix ι' ι'' ℂ) :
    tprod P (texp x A' Q) = texp x A (tprod P Q) := by
  have h1 : ∀ n (M : Matrix ι' ι'' ℂ), P n * (A' * M) = A * (P n * M) := by
    intro n M; rw [← Matrix.mul_assoc, hP, Matrix.mul_assoc]
  refine fin3_ext ?_ ?_ ?_ <;>
    simp only [texp_0, texp_1, texp_2, tprod_0, tprod_1, tprod_2, Matrix.mul_add, Matrix.mul_smul,
      h1] <;> module

theorem texp_intw [Fintype ι] [Fintype ι'] (x : ℂ) (A : Matrix ι ι ℂ) (A' : Matrix ι' ι' ℂ)
    (P : Fin 3 → Matrix ι ι' ℂ) (hP : ∀ n, A * P n = P n * A') (n : Fin 3) :
    A * texp x A P n = texp x A P n * A' := by
  have h1 : ∀ m, A * (A * P m) = A * P m * A' := by
    intro m
    calc A * (A * P m) = A * (P m * A') := by rw [hP m]
      _ = A * P m * A' := (Matrix.mul_assoc _ _ _).symm
  have h2 : ∀ m, A * (A * (A * P m)) = A * (A * P m) * A' := by
    intro m
    calc A * (A * (A * P m)) = A * (A * P m * A') := by rw [h1 m]
      _ = A * (A * P m) * A' := (Matrix.mul_assoc _ _ _).symm
  fin_cases n
  · exact hP 0
  · show A * texp x A P 1 = texp x A P 1 * A'
    rw [texp_1, Matrix.mul_add, Matrix.mul_smul, hP 1, h1 0, Matrix.add_mul, Matrix.smul_mul]
  · show A * texp x A P 2 = texp x A P 2 * A'
    rw [texp_2, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hP 2, h1 1, h2 0,
      Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]

theorem texp_smul [Fintype ι] (x c : ℂ) (A : Matrix ι ι ℂ) (P : Fin 3 → Matrix ι ι' ℂ) :
    texp x A (c • P) = c • texp x A P := by
  refine fin3_ext ?_ ?_ ?_ <;>
    simp only [texp_0, texp_1, texp_2, Pi.smul_apply, Matrix.mul_smul] <;> module

/-- The complex form of a real matrix. -/
abbrev cC (M : Matrix ι ι' ℝ) : Matrix ι ι' ℂ := M.map (fun x : ℝ => (x : ℂ))

/-- The real part of a complex matrix. -/
abbrev cre (M : Matrix ι ι' ℂ) : Matrix ι ι' ℝ := M.map Complex.re

/-- The imaginary part of a complex matrix. -/
abbrev cim (M : Matrix ι ι' ℂ) : Matrix ι ι' ℝ := M.map Complex.im

theorem cC_mul [Fintype ι'] (M : Matrix ι ι' ℝ) (N : Matrix ι' ι'' ℝ) : cC (M * N) = cC M * cC N := by
  ext i j; simp [Matrix.mul_apply]

theorem cre_cC_mul [Fintype ι] (A : Matrix ι ι ℝ) (M : Matrix ι ι' ℂ) : cre (cC A * M) = A * cre M := by
  ext i j; simp [Matrix.mul_apply, Complex.re_sum]

theorem cim_cC_mul [Fintype ι] (A : Matrix ι ι ℝ) (M : Matrix ι ι' ℂ) : cim (cC A * M) = A * cim M := by
  ext i j; simp [Matrix.mul_apply, Complex.im_sum]

/-- The real part of `texp` with a real exponent and a real matrix. -/
theorem cre_texp [Fintype ι] (A : Matrix ι ι ℝ) (x : ℝ) (P : Fin 3 → Matrix ι ι' ℂ) :
    (fun n => cC (cre (texp (x : ℂ) (cC A) P n))) = texp (x : ℂ) (cC A) (fun m => cC (cre (P m))) := by
  have hx : (x : ℂ) ^ 2 / 2 = ((x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  refine fin3_ext ?_ ?_ ?_ <;> ext i j <;> simp only [texp_0, texp_1, texp_2, hx] <;>
    simp [Matrix.mul_apply, Complex.re_sum, Finset.mul_sum, sq]

/-- The imaginary part of `texp` with a real exponent and a real matrix. -/
theorem cim_texp [Fintype ι] (A : Matrix ι ι ℝ) (x : ℝ) (P : Fin 3 → Matrix ι ι' ℂ) :
    (fun n => cC (cim (texp (x : ℂ) (cC A) P n))) = texp (x : ℂ) (cC A) (fun m => cC (cim (P m))) := by
  have hx : (x : ℂ) ^ 2 / 2 = ((x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  refine fin3_ext ?_ ?_ ?_ <;> ext i j <;> simp only [texp_0, texp_1, texp_2, hx] <;>
    simp [Matrix.mul_apply, Complex.im_sum, Finset.mul_sum, sq]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

theorem tendsto_rate (C c' : ℝ) (hc' : 0 < c') :
    Tendsto (fun m : ℕ => C * Real.exp (-(c' * m))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => c' * (m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc'
  have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
  simpa using h2.const_mul C

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow Filter Topology
open scoped ENNReal
variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}
variable (Fd : YMFlow.M2.PertFlow K q)

theorem flow_c_pos : 0 < Fd.c := (Fd.W 0 0).c_pos

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {Fi Co : Type}

theorem traceArg_injective {d : ℕ} :
    Injective fun p : (Fi × Fi × LieIdx N) × (Fin d → MSlot Fi Co N) => traceArg p.1 p.2 := by
  rintro ⟨⟨x, y, α⟩, s⟩ ⟨⟨x', y', α'⟩, s'⟩ h
  simp only [traceArg] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Fin.cons_zero, Fin.cons_one, Prod.mk.injEq, Sum.inl.injEq] at h0 h1
  have hs : s = s' := by
    funext k
    simpa [Fin.cons_succ] using congrFun h k.succ.succ
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨rfl, -⟩ := h1
  rw [hs]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix
open YMFlow
variable {N : ℕ}

theorem inner_eq (X Y : Lie N) : inner ℝ X Y = -((X.mat * Y.mat).trace).re / N := rfl

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem log_three_gt : 1 + 1 / 40 < Real.log 3 := by
  have he := Real.exp_one_lt_d9
  have hpos : 0 < 3 / Real.exp 1 := by positivity
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp, inv_div] at h1
  have : Real.exp 1 / 3 < 0.9061 := by rw [div_lt_iff₀ (by norm_num)]; norm_num at he ⊢; linarith
  linarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

/-- Intertwining. -/
def Intw [Fintype ι] [Fintype ι'] (A : Matrix ι ι ℂ) (A' : Matrix ι' ι' ℂ) (K : TKernelC ι ι') : Prop :=
  ∀ n y y', A * K n y y' = K n y y' * A'

/-- The exponent `a₀(y'₁ - y₁)` of a magnetic translation. -/
def mr (a y y' : Pt ℤ) : ℝ := (a 0 : ℝ) * ((y' 1 : ℝ) - (y 1 : ℝ))

/-- Invariance under the magnetic translations. -/
def MagInv [Fintype ι] (A : Matrix ι ι ℂ) (K : TKernelC ι ι') : Prop :=
  ∀ a y y', (fun n => K n (y + a) (y' + a)) = texp (mr a y y' : ℂ) A (fun n => K n y y')

/-- Kernel bounds of all three coefficients. -/
def KBt (K : TKernelC ι ι') : Prop := ∀ n, KB (K n)

/-- `z₀z₁/2`. -/
def hz2 (z : Pt ℤ) : ℝ := (z 0 : ℝ) * (z 1 : ℝ) / 2

/-- The coefficients read on the row `y = 0`. -/
def kz0 [Fintype ι] (A : Matrix ι ι ℂ) (K : TKernelC ι ι') (z : Pt ℤ) : Fin 3 → Matrix ι ι' ℂ :=
  texp (-(hz2 z : ℂ)) A (fun n => K n 0 z)

/-- A crude bound of the entries of `A`. -/
def mb [Fintype ι] [Fintype ι'] (A : Matrix ι ι' ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖

theorem mb_nonneg [Fintype ι] [Fintype ι'] (A : Matrix ι ι' ℂ) : 0 ≤ mb A := by
  unfold mb; positivity

theorem entry_le_mb [Fintype ι] [Fintype ι'] (A : Matrix ι ι' ℂ) (i : ι) (j : ι') : ‖A i j‖ ≤ mb A := by
  unfold mb
  calc ‖A i j‖ ≤ ∑ j', ‖A i j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖A i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖A i' j'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖) (fun _ _ => by positivity)
          (Finset.mem_univ i)

theorem mul_entry_le [Fintype ι] (A : Matrix ι ι ℂ) (M : Matrix ι ι' ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ k l, ‖M k l‖ ≤ B) (i : ι) (j : ι') : ‖(A * M) i j‖ ≤ mb A * B := by
  rw [Matrix.mul_apply]
  calc ‖∑ k, A i k * M k j‖ ≤ ∑ k, ‖A i k * M k j‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖A i k‖ * B := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM k j) (norm_nonneg _)
    _ = (∑ k, ‖A i k‖) * B := by rw [Finset.sum_mul]
    _ ≤ mb A * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        unfold mb
        exact Finset.single_le_sum (f := fun i' => ∑ j', ‖A i' j'‖) (fun _ _ => by positivity)
          (Finset.mem_univ i)

/-- The entries of `texp`. -/
theorem texp_entry_le [Fintype ι] (x : ℂ) (A : Matrix ι ι ℂ) (P : Fin 3 → Matrix ι ι' ℂ) {B : ℝ}
    (hB : 0 ≤ B) (hP : ∀ m k l, ‖P m k l‖ ≤ B) (n : Fin 3) (i : ι) (j : ι') :
    ‖texp x A P n i j‖ ≤ (1 + ‖x‖) ^ 2 * (1 + mb A) ^ 2 * B := by
  have hA := mb_nonneg A
  have hx := norm_nonneg x
  have h1 : ∀ m k l, ‖(A * P m) k l‖ ≤ mb A * B := fun m k l => mul_entry_le A (P m) hB (hP m) k l
  have h2 : ∀ m k l, ‖(A * (A * P m)) k l‖ ≤ mb A * (mb A * B) :=
    fun m k l => mul_entry_le A (A * P m) (by positivity) (h1 m) k l
  have hb : B ≤ (1 + ‖x‖) ^ 2 * (1 + mb A) ^ 2 * B := by
    have : 1 ≤ (1 + ‖x‖) ^ 2 * (1 + mb A) ^ 2 := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
    nlinarith
  fin_cases n
  · exact (hP 0 i j).trans hb
  · show ‖texp x A P 1 i j‖ ≤ _
    rw [texp_1, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have k : 1 + ‖x‖ * mb A ≤ (1 + ‖x‖) ^ 2 * (1 + mb A) ^ 2 := by
      have e1 : 1 + ‖x‖ ≤ (1 + ‖x‖) ^ 2 := by nlinarith
      have e2 : 1 + mb A ≤ (1 + mb A) ^ 2 := by nlinarith
      have := mul_le_mul e1 e2 (by positivity) (by positivity)
      nlinarith
    calc ‖P 1 i j + x * (A * P 0) i j‖ ≤ B + ‖x‖ * (mb A * B) := by
          refine (norm_add_le _ _).trans (add_le_add (hP 1 i j) ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h1 0 i j) hx
      _ = (1 + ‖x‖ * mb A) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k hB
  · show ‖texp x A P 2 i j‖ ≤ _
    rw [texp_2, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hx2 : ‖x ^ 2 / 2‖ ≤ ‖x‖ ^ 2 := by
      rw [norm_div, norm_pow]; simp only [RCLike.norm_ofNat]
      nlinarith [sq_nonneg ‖x‖]
    calc ‖P 2 i j + x * (A * P 1) i j + x ^ 2 / 2 * (A * (A * P 0)) i j‖
        ≤ B + ‖x‖ * (mb A * B) + ‖x‖ ^ 2 * (mb A * (mb A * B)) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (hP 2 i j) ?_)) ?_)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h1 1 i j) hx
          · rw [norm_mul]; exact mul_le_mul hx2 (h2 0 i j) (norm_nonneg _) (by positivity)
      _ = (1 + ‖x‖ * mb A + (‖x‖ * mb A) ^ 2) * B := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          have e1 : 1 + ‖x‖ * mb A ≤ (1 + ‖x‖) * (1 + mb A) := by nlinarith
          have e2 : 1 + ‖x‖ * mb A + (‖x‖ * mb A) ^ 2 ≤ (1 + ‖x‖ * mb A) ^ 2 := by
            nlinarith [mul_nonneg hx hA]
          have e3 : (1 + ‖x‖ * mb A) ^ 2 ≤ ((1 + ‖x‖) * (1 + mb A)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) e1 2
          nlinarith

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}
variable {Fi Co : Type}

theorem join_sub_left (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) {F F' : MKern Fi Co N (p + 1)}
    (G : MKern Fi Co N (p' + 1)) (s : Fin d → MSlot Fi Co N) (hF : MKern.JoinSummable Γ h F G s)
    (hF' : MKern.JoinSummable Γ h F' G s) :
    MKern.join Γ h (fun u => F u - F' u) G s = MKern.join Γ h F G s - MKern.join Γ h F' G s := by
  simp only [MKern.join]
  rw [← hF.of_abs.tsum_sub hF'.of_abs]
  refine tsum_congr fun t => ?_
  simp only [joinTerm]; ring

theorem join_sub_right (Γ : Fi → Fi → ℝ) {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N (p + 1))
    {G G' : MKern Fi Co N (p' + 1)} (s : Fin d → MSlot Fi Co N) (hG : MKern.JoinSummable Γ h F G s)
    (hG' : MKern.JoinSummable Γ h F G' s) :
    MKern.join Γ h F (fun u => G u - G' u) s = MKern.join Γ h F G s - MKern.join Γ h F G' s := by
  simp only [MKern.join]
  rw [← hG.of_abs.tsum_sub hG'.of_abs]
  refine tsum_congr fun t => ?_
  simp only [joinTerm]; ring

theorem sym_sub_GraphsTorus {d : ℕ} (F G : MKern Fi Co N d) :
    MKern.sym (fun u => F u - G u) = fun s => MKern.sym F s - MKern.sym G s := by
  funext s
  simp only [MKern.sym, Finset.sum_sub_distrib, mul_sub]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ} {β : ℝ} (R : WeaklyLocal N β)

/-- `|A|_{e,D} ≤ (log β)^D` bounds every component. -/
theorem norm_le_of_weightedSup {A : Field ℤ (Lie N)} {e : Link ℤ} {D X : ℝ} (hX : 0 ≤ X)
    (hA : weightedSup A e D ≤ ENNReal.ofReal X) (f : Link ℤ) :
    ‖A f‖ ≤ X * (1 + (ldist e f : ℝ)) ^ D := by
  have h1 : ENNReal.ofReal (‖A f‖ / (1 + (ldist e f : ℝ)) ^ D) ≤ ENNReal.ofReal X :=
    (le_iSup (fun f => ENNReal.ofReal (‖A f‖ / (1 + (ldist e f : ℝ)) ^ D)) f).trans hA
  rw [ENNReal.ofReal_le_ofReal_iff hX] at h1
  have hpos : 0 < (1 + (ldist e f : ℝ)) ^ D := Real.rpow_pos_of_pos (by positivity) D
  rwa [div_le_iff₀ hpos] at h1

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {N : ℕ}

/-- The point symmetry of a symmetry. -/
def ptOf (Θ : Sym ℤ) : PointSym := (Θ.perm, Θ.flip)

/-- A symmetry is its point symmetry after its translation. -/
theorem sym_pull_eq {G : Type} [Group G] (Θ : Sym ℤ) (U : Field ℤ G) :
    Θ.pull U = ((ptOf Θ).toSym : Sym ℤ).pull (translate Θ.shift U) := by
  funext e
  obtain ⟨x, i⟩ := e
  have h : Θ.apply x = ((ptOf Θ).toSym : Sym ℤ).apply x + Θ.shift := by
    funext k
    simp [Sym.apply, PointSym.toSym, Sym.sgn, ptOf]
  simp only [Sym.pull, Sym.applyLink, translate, h]
  simp only [PointSym.toSym, ptOf]
  split_ifs <;> simp [sub_add_eq_add_sub]

/-- `(x, Y) ↦ (σx + s, σY)`. -/
def symEquiv (σ : PointSym) (s : Pt ℤ) : Pt ℤ × Finset (Link ℤ) ≃ Pt ℤ × Finset (Link ℤ) where
  toFun t := (YMFlow.Lib.LatticeSym.ap σ t.1 + s, σ.imageSet t.2)
  invFun t := (YMFlow.Lib.LatticeSym.ap (inversePointSym σ) (t.1 - s), (inversePointSym σ).imageSet t.2)
  left_inv t := by
    simp only [add_sub_cancel_right, YMFlow.Lib.LatticeSym.ap_ap_inv, YMFlow.Lib.LatticeSym.imageSet_inv_imageSet]
  right_inv t := by
    simp only [YMFlow.Lib.LatticeSym.ap_inv_ap, sub_add_cancel, YMFlow.Lib.LatticeSym.imageSet_imageSet_inv]

end YMFlow.Lib.Misc

namespace YMFlow.Lib.Misc

open YMFlow
variable {ι ι' ι'' κ : Type}

/-- Right multiplication by a matrix as an additive map. -/
def rmulH [Fintype ι'] (A : Matrix ι' ι'' ℂ) : Matrix ι ι' ℂ →+ Matrix ι ι'' ℂ where
  toFun M := M * A
  map_zero' := Matrix.zero_mul A
  map_add' M N := Matrix.add_mul M N A

theorem cont_rmulH [Fintype ι'] (A : Matrix ι' ι'' ℂ) : Continuous (rmulH (ι := ι) A) :=
  continuous_id.matrix_mul continuous_const

theorem mul_tsum [Fintype ι] {α : Type} (A : Matrix ι ι' ℂ) {f : α → Matrix ι' ι'' ℂ}
    [Fintype ι'] (hf : Summable f) : A * ∑' a, f a = ∑' a, A * f a := by
  let g : Matrix ι' ι'' ℂ →+ Matrix ι ι'' ℂ :=
    { toFun := fun M => A * M, map_zero' := Matrix.mul_zero A, map_add' := Matrix.mul_add A }
  exact hf.map_tsum g (continuous_const.matrix_mul continuous_id)

theorem summable_mul_left [Fintype ι'] {α : Type} (A : Matrix ι ι' ℂ) {f : α → Matrix ι' ι'' ℂ}
    (hf : Summable f) : Summable fun a => A * f a := by
  let g : Matrix ι' ι'' ℂ →+ Matrix ι ι'' ℂ :=
    { toFun := fun M => A * M, map_zero' := Matrix.mul_zero A, map_add' := Matrix.mul_add A }
  exact hf.map g (continuous_const.matrix_mul continuous_id)

theorem tsum_mul [Fintype ι'] {α : Type} (A : Matrix ι' ι'' ℂ) {f : α → Matrix ι ι' ℂ}
    (hf : Summable f) : (∑' a, f a) * A = ∑' a, f a * A :=
  hf.map_tsum (rmulH A) (cont_rmulH A)

/-- `texp` commutes with sums. -/
theorem texp_tsum [Fintype ι] {α : Type} (x : ℂ) (A : Matrix ι ι ℂ) (P : α → Fin 3 → Matrix ι ι' ℂ)
    (hP : ∀ m, Summable fun v => P v m) (n : Fin 3) :
    ∑' v, texp x A (P v) n = texp x A (fun m => ∑' v, P v m) n := by
  have s1 : ∀ m, Summable fun v => x • (A * P v m) :=
    fun m => (summable_mul_left A (hP m)).const_smul x
  have s2 : ∀ m, Summable fun v => (x ^ 2 / 2) • (A * (A * P v m)) :=
    fun m => (summable_mul_left A (summable_mul_left A (hP m))).const_smul _
  fin_cases n
  · rfl
  · show ∑' v, texp x A (P v) 1 = texp x A (fun m => ∑' v, P v m) 1
    simp only [texp_1]
    rw [(hP 1).tsum_add (s1 0), Summable.tsum_const_smul _ (summable_mul_left A (hP 0)),
      mul_tsum A (hP 0)]
  · show ∑' v, texp x A (P v) 2 = texp x A (fun m => ∑' v, P v m) 2
    simp only [texp_2]
    rw [((hP 2).add (s1 1)).tsum_add (s2 0), (hP 2).tsum_add (s1 1),
      Summable.tsum_const_smul _ (summable_mul_left A (hP 1)),
      Summable.tsum_const_smul _ (summable_mul_left A (summable_mul_left A (hP 0))),
      mul_tsum A (hP 1), mul_tsum A (hP 0), mul_tsum A (summable_mul_left A (hP 0))]

end YMFlow.Lib.Misc
