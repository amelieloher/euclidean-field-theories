module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series01

/-!
# YMFlow.Lib.Series.Series02

Library subject `Series`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.HeatOps.Basic`
- `YMFlow.M2.Proofs.LiftAll.Bound`
- `YMFlow.M2.Proofs.TaylorRules.Sums`
- `YMFlow.M2.Proofs.GraphsTorus.Decay`
- `YMFlow.M2.Proofs.HeatOps.Decay`
- `YMFlow.M2.Proofs.JetForm.Series`
- `YMFlow.M2.Proofs.Localisation.Sums`
- `YMFlow.M2.Proofs.PertConv.Comp`
- `YMFlow.M2.Proofs.Image.Series`
- `YMFlow.M2.Proofs.JetForm.Eval`
- `YMFlow.M2.Proofs.LaplaceAsymp.CumId`
- `YMFlow.M2.Proofs.LaplaceAsymp.LogCum`
- `YMFlow.M2.Proofs.LaplaceRadius.QLip`
- `YMFlow.M2.Proofs.Localisation.Gauss`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The anchored sum `Σ'_{es : es i = x} e^{r diam es} Σ_α Φ(es, α)` of a nonnegative function of the tuples. -/
def anch {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    (Φ : (Fin d → X × LieIdx N) → ℝ≥0∞) (x : X) (i : Fin d) : ℝ≥0∞ :=
  ∑' es : {es : Fin d → X // es i = x}, ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos es.1)) *
    ∑ α : Fin d → LieIdx N, Φ (fun k => (es.1 k, α k))

theorem kernANorm_eq {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    (F : (Fin d → X × LieIdx N) → ℝ) :
    YMFlow.M2.kernANorm pos r F = ⨆ (x : X) (i : Fin d), anch pos r (fun s => ‖F s‖ₑ) x i := rfl

theorem anch_le_kernANorm {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    (F : (Fin d → X × LieIdx N) → ℝ) (x : X) (i : Fin d) :
    anch pos r (fun s => ‖F s‖ₑ) x i ≤ YMFlow.M2.kernANorm pos r F := by
  rw [kernANorm_eq]
  exact le_iSup₂ (f := fun x i => anch pos r (fun s => ‖F s‖ₑ) x i) x i

theorem ofReal_exp_mono {r r' : ℝ} {n n' : ℕ} (hr : 0 ≤ r') (hrr : r ≤ r') (hn : n ≤ n') :
    ENNReal.ofReal (Real.exp (r * n)) ≤ ENNReal.ofReal (Real.exp (r' * n')) := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  calc r * (n : ℝ) ≤ r' * n := mul_le_mul_of_nonneg_right hrr (Nat.cast_nonneg n)
    _ ≤ r' * n' := mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hr

/-- The tuples with the link `x` at the slot `j`, as pairs of links and colours. -/
def slotPairEquiv {X : Type} {d : ℕ} (x : X) (j : Fin d) :
    {u : Fin d → X × LieIdx N // (u j).1 = x} ≃ {es : Fin d → X // es j = x} × (Fin d → LieIdx N) where
  toFun u := (⟨fun k => (u.1 k).1, u.2⟩, fun k => (u.1 k).2)
  invFun p := ⟨fun k => (p.1.1 k, p.2 k), p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **KA** (weighted): an injective family of tuples with the link `x` at the slot `j`, each with its weight
`e^{r diam}`, sums to at most the anchored sum. -/
theorem tsum_le_anch' {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    (Φ : (Fin d → X × LieIdx N) → ℝ≥0∞) (x : X) (j : Fin d) {ι : Type} (φ : ι → (Fin d → X × LieIdx N))
    (hφ : Injective φ) (hj : ∀ i, (φ i j).1 = x) :
    ∑' i, ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos (fun k => (φ i k).1))) * Φ (φ i) ≤ anch pos r Φ x j := by
  let ψ : ι → {u : Fin d → X × LieIdx N // (u j).1 = x} := fun i => ⟨φ i, hj i⟩
  have hψ : Injective ψ := fun a b h => hφ (congrArg Subtype.val h)
  refine (ENNReal.tsum_comp_le_tsum_of_injective hψ
    (fun u => ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam pos (fun k => (u.1 k).1))) * Φ u.1)).trans ?_
  rw [← (slotPairEquiv (N := N) x j).symm.tsum_eq, ENNReal.tsum_prod']
  refine le_of_eq (tsum_congr fun es => ?_)
  rw [tsum_fintype, Finset.mul_sum]
  rfl

/-- **KA**: an injective family of tuples with the link `x` at the slot `j` sums to at most the anchored sum. -/
theorem tsum_le_anch {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (Φ : (Fin d → X × LieIdx N) → ℝ≥0∞) (x : X) (j : Fin d) {ι : Type} (φ : ι → (Fin d → X × LieIdx N))
    (hφ : Injective φ) (hj : ∀ i, (φ i j).1 = x) : ∑' i, Φ (φ i) ≤ anch pos r Φ x j :=
  (ENNReal.tsum_le_tsum fun _ => le_mul_of_one_le_left zero_le (YMFlow.Lib.Misc.one_le_ofReal_exp hr _)).trans
    (tsum_le_anch' pos r Φ x j φ hφ hj)

theorem le_anch {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {r : ℝ} (hr : 0 ≤ r) {d : ℕ}
    (Φ : (Fin d → X × LieIdx N) → ℝ≥0∞) (s : Fin d → X × LieIdx N) (j : Fin d) :
    Φ s ≤ anch pos r Φ (s j).1 j := by
  have h := tsum_le_anch pos hr Φ (s j).1 j (fun _ : Unit => s) (fun _ _ _ => rfl) (fun _ => rfl)
  rwa [tsum_fintype, Fintype.sum_unique] at h

theorem anch_mono {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) (r : ℝ) {d : ℕ}
    {Φ Ψ : (Fin d → X × LieIdx N) → ℝ≥0∞} (h : ∀ s, Φ s ≤ Ψ s) (x : X) (j : Fin d) :
    anch pos r Φ x j ≤ anch pos r Ψ x j :=
  ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (Finset.sum_le_sum fun _ _ => h _) _

theorem summable_of_enorm {ι : Type} {f : ι → ℝ} (h : ∑' i, ‖f i‖ₑ ≠ ⊤) : Summable f :=
  Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 h)

theorem kernANorm_mono_rate {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {r r' : ℝ}
    (hr : 0 ≤ r) (hrr : r ≤ r') {d : ℕ} (F : (Fin d → X × LieIdx N) → ℝ) :
    YMFlow.M2.kernANorm pos r F ≤ YMFlow.M2.kernANorm pos r' F := by
  rw [kernANorm_eq, kernANorm_eq]
  exact iSup₂_mono fun x i => ENNReal.tsum_le_tsum fun es =>
    mul_le_mul_left (ofReal_exp_mono (hr.trans hrr) hrr le_rfl) _

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow Matrix

theorem sumsq_le_hsq {k : Dir → ℝ} (hk : k ∈ kbox) : ∑ i, k i ^ 2 ≤ Real.pi ^ 2 / 4 * hsq k := by
  unfold hsq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [YMFlow.Lib.Misc.normSq_hvec_F2_1]
  have hb : |k i| ≤ Real.pi := abs_le.2 ⟨hk.1 i, hk.2 i⟩
  have := YMFlow.Lib.Misc.sin_sq_lower hb
  have hp := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at this
  nlinarith

theorem sumsq_le_box {k : Dir → ℝ} (hk : k ∈ kbox) : ∑ i, k i ^ 2 ≤ 4 * Real.pi ^ 2 := by
  calc ∑ i, k i ^ 2 ≤ ∑ _i : Dir, Real.pi ^ 2 := Finset.sum_le_sum fun i _ => by
        have hb : |k i| ≤ Real.pi := abs_le.2 ⟨hk.1 i, hk.2 i⟩
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = 4 * Real.pi ^ 2 := by simp

theorem sumsq_pos {k : Dir → ℝ} (hk : k ≠ 0) : 0 < ∑ i, k i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  have : 0 < k i ^ 2 := by have : k i ≠ 0 := hi; positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => k i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow YMFlow.M2
variable {N : ℕ}

theorem le_ptDiam {m : ℕ} (xs : Fin m → Pt ℤ) (i j : Fin m) : pdist (xs i) (xs j) ≤ YMFlow.M2.ptDiam xs :=
  Finset.le_sup (f := fun st : Fin m × Fin m => pdist (xs st.1) (xs st.2)) (Finset.mem_univ (i, j))

theorem ptDiam_le {m : ℕ} (xs : Fin m → Pt ℤ) {D : ℕ} (h : ∀ i j, pdist (xs i) (xs j) ≤ D) :
    YMFlow.M2.ptDiam xs ≤ D :=
  Finset.sup_le fun st _ => h st.1 st.2

theorem ptDiam_mono {m m' : ℕ} (xs : Fin m → Pt ℤ) (ys : Fin m' → Pt ℤ)
    (h : ∀ i, ∃ j, xs i = ys j) : YMFlow.M2.ptDiam xs ≤ YMFlow.M2.ptDiam ys :=
  ptDiam_le xs fun i j => by
    obtain ⟨i', hi⟩ := h i
    obtain ⟨j', hj⟩ := h j
    rw [hi, hj]
    exact le_ptDiam ys i' j'

theorem pdist_le_ptDiam_append {m k : ℕ} (xs : Fin m → Pt ℤ) (ys : Fin k → Pt ℤ) (i : Fin m)
    (j : Fin k) : pdist (xs i) (ys j) ≤ YMFlow.M2.ptDiam (Fin.append xs ys) := by
  have := le_ptDiam (Fin.append xs ys) (Fin.castAdd k i) (Fin.natAdd m j)
  simpa using this

/-- Products over tuples of a summable nonnegative function are summable. -/
theorem summable_pi_prod_TaylorRules {α : Type} (g : α → ℝ) (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n) :
    ∀ m : ℕ, Summable fun x : Fin m → α => ∏ i, g (x i)
  | 0 => by simpa using (summable_of_hasFiniteSupport (f := fun _ : Fin 0 → α => (1 : ℝ))
      (Set.toFinite _))
  | m + 1 => by
    have ih := YMFlow.Lib.Series.summable_pi_prod_TaylorRules g hg hg0 m
    have h2 := Summable.mul_of_nonneg hg ih hg0 (fun x => Finset.prod_nonneg fun i _ => hg0 _)
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => α)).summable_iff]
    refine h2.congr fun x => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- The dependent version: products of summable nonnegative functions on the factors of a pi type. -/
theorem summable_pi_prod_dep : ∀ (m : ℕ) (β : Fin m → Type) (g : ∀ i, β i → ℝ),
    (∀ i, Summable (g i)) → (∀ i b, 0 ≤ g i b) → Summable fun x : (∀ i, β i) => ∏ i, g i (x i)
  | 0, β, g, _, _ => by
    simpa using (summable_of_hasFiniteSupport (f := fun _ : (∀ i : Fin 0, β i) => (1 : ℝ))
      (Set.toFinite _))
  | m + 1, β, g, hg, hg0 => by
    have ih := summable_pi_prod_dep m (fun i => β i.succ) (fun i => g i.succ) (fun i => hg _)
      (fun i => hg0 _)
    have h2 := Summable.mul_of_nonneg (hg 0) ih (hg0 0)
      (fun x => Finset.prod_nonneg fun i _ => hg0 _ _)
    rw [← (Fin.consEquiv β).summable_iff]
    refine h2.congr fun x => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- `(1 + r)^q ≤ K e^{b r}`. -/
theorem one_add_pow_le_exp {b : ℝ} (hb : 0 < b) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ q ≤ K * Real.exp (b * r) := by
  refine ⟨q.factorial * Real.exp b / b ^ q, by positivity, fun r hr => ?_⟩
  have h := Real.pow_div_factorial_le_exp (x := b * (1 + r)) (by positivity) q
  have hq : (0 : ℝ) < q.factorial := by exact_mod_cast q.factorial_pos
  rw [div_le_iff₀ hq, mul_pow] at h
  have hbq : 0 < b ^ q := pow_pos hb q
  have e1 : Real.exp (b * (1 + r)) = Real.exp b * Real.exp (b * r) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hbq]
  nlinarith [h]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2

theorem nonneg_of_decay {X Y : Type} {Γ : X → Y → ℝ} {C₀ : ℝ} {f : X → Y → ℝ}
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (f e e')) (e : X) (e' : Y) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hΓ e e')) (Real.exp_pos _)

/-- The weight `e^{ρ d}` times a kernel with decay at the rate `c₀ > ρ`. -/
theorem weight_le {ρ c₀ C₀ : ℝ} (hC : 0 ≤ C₀) {v : ℝ} {m : ℕ} (hv : |v| ≤ C₀ * Real.exp (-(c₀ * (m : ℕ)))) : ENNReal.ofReal (Real.exp (ρ * m)) * ‖v‖ₑ ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal (Real.exp (-((c₀ - ρ) * m))) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (ρ * m) * |v| ≤ Real.exp (ρ * m) * (C₀ * Real.exp (-(c₀ * m))) :=
        mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    _ = C₀ * Real.exp (-((c₀ - ρ) * m)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- `Σ_v e^{-a|x - v|} = S(a)` in `[0, ∞]`. -/
theorem tsum_ofReal_exp_pt {a : ℝ} (ha : 0 < a) (x : Pt ℤ) :
    ∑' v : Pt ℤ, ENNReal.ofReal (Real.exp (-(a * (pdist x v : ℝ)))) = ENNReal.ofReal (YMFlow.Lib.Misc.Sp a) := by
  rw [YMFlow.Lib.Misc.Sp, ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_exp_pt ha),
    ← (Equiv.subLeft x).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Equiv.subLeft_apply]
  rw [← YMFlow.Lib.LatticeSym.pdist_sub_zero x (x - v), sub_sub_cancel]

/-- `Σ_c e^{-a|x - b c|}` over the coarse links. -/
theorem tsum_coarse_le {b : ℕ} (hb : b ≠ 0) {a : ℝ} (ha : 0 < a) (x : Pt ℤ) :
    ∑' c : Link ℤ, ENNReal.ofReal (Real.exp (-(a * (pdist x (coarseZ b c.1) : ℝ)))) ≤
      4 * ENNReal.ofReal (YMFlow.Lib.Misc.Sp a) := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := ENNReal.tsum_comp_le_tsum_of_injective (YMFlow.Lib.Misc.coarseZ_injective hb)
    (fun z => ENNReal.ofReal (Real.exp (-(a * (pdist x z : ℝ)))))
  rw [tsum_ofReal_exp_pt ha] at h
  exact mul_le_mul_right h _

/-- `Σ_{e} e^{-a|x - e|}` over the links of `ℤ⁴` is at most `4 S(a)`. -/
theorem tsum_ofReal_exp_link {a : ℝ} (ha : 0 < a) (x : Pt ℤ) :
    ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (-(a * (pdist x e.1 : ℝ)))) = 4 * ENNReal.ofReal (YMFlow.Lib.Misc.Sp a) := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  simp only [tsum_ofReal_exp_pt ha x, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- The line norm of `Γ` on the fine slots at a rate `ρ < c₀`. -/
theorem lineNorm_gam_le {b : ℕ} {Γ : Link ℤ → Link ℤ → ℝ} {c₀ C₀ ρ : ℝ} (hρ : ρ < c₀)
    (hΓ : ∀ e e', |Γ e e'| ≤ C₀ * Real.exp (-(c₀ * ldist e e'))) :
    YMFlow.M2.lineNorm (YMFlow.M2.posZ b ∘ Sum.inl) (YMFlow.M2.posZ b ∘ Sum.inl) ρ (fun x y : FineZ b => Γ x.1 y.1) ≤
      ENNReal.ofReal (4 * C₀ * YMFlow.Lib.Misc.Sp (c₀ - ρ)) := by
  have hC : 0 ≤ C₀ := nonneg_of_decay hΓ ((0 : Pt ℤ), (0 : Dir)) ((0 : Pt ℤ), (0 : Dir))
  have ha : 0 < c₀ - ρ := by linarith
  have hB : ∀ p : Pt ℤ, ∑' e : Link ℤ, ENNReal.ofReal C₀ *
      ENNReal.ofReal (Real.exp (-((c₀ - ρ) * (pdist p e.1 : ℝ)))) = ENNReal.ofReal (4 * C₀ * YMFlow.Lib.Misc.Sp (c₀ - ρ)) :=
    fun p => by
      rw [ENNReal.tsum_mul_left, tsum_ofReal_exp_link ha, ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hC]
      congr 1; ring
  refine max_le (iSup_le fun x => ?_) (iSup_le fun y => ?_)
  · refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun e : Link ℤ => ENNReal.ofReal (Real.exp (ρ * (pdist x.1.1 e.1 : ℝ))) * ‖Γ x.1 e‖ₑ)).trans ?_
    rw [← hB x.1.1]
    exact ENNReal.tsum_le_tsum fun e => weight_le hC (hΓ x.1 e)
  · refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun e : Link ℤ => ENNReal.ofReal (Real.exp (ρ * (pdist e.1 y.1.1 : ℝ))) * ‖Γ e y.1‖ₑ)).trans ?_
    rw [← hB y.1.1]
    refine ENNReal.tsum_le_tsum fun e => ?_
    have := weight_le (ρ := ρ) hC (hΓ e y.1)
    rw [YMFlow.Lib.LatticeSym.pdist_comm' y.1.1 e.1]
    exact this

/-- The line norm of the slot kernel of `S_J` at a rate `ρ < c₀`. -/
theorem lineNorm_slotS_le {b : ℕ} (hb : b ≠ 0) {J : Link ℤ → Link ℤ → ℝ} {c₀ C₀ ρ : ℝ} (hρ : ρ < c₀)
    (hJ : ∀ e f, |J e f| ≤ C₀ * Real.exp (-(c₀ * pdist e.1 (coarseZ b f.1)))) :
    YMFlow.M2.lineNorm (YMFlow.M2.posZ b) (YMFlow.M2.posZ b ∘ Sum.inr) ρ (slotS (fun x c => J x.1 c)) ≤
      ENNReal.ofReal (1 + 4 * C₀ * YMFlow.Lib.Misc.Sp (c₀ - ρ)) := by
  have hC : 0 ≤ C₀ := nonneg_of_decay hJ ((0 : Pt ℤ), (0 : Dir)) ((0 : Pt ℤ), (0 : Dir))
  have ha : 0 < c₀ - ρ := by linarith
  have h4 : 0 ≤ 4 * C₀ * YMFlow.Lib.Misc.Sp (c₀ - ρ) := by have := YMFlow.Lib.Misc.Sp_nonneg (c₀ - ρ); positivity
  have hsplit : ENNReal.ofReal (1 + 4 * C₀ * YMFlow.Lib.Misc.Sp (c₀ - ρ)) =
      1 + ENNReal.ofReal C₀ * (4 * ENNReal.ofReal (YMFlow.Lib.Misc.Sp (c₀ - ρ))) := by
    rw [ENNReal.ofReal_add zero_le_one h4, ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hC]
    congr 2; ring
  have hdiag : ∀ (c' : Link ℤ) (g : Link ℤ → Pt ℤ),
      ∑' c : Link ℤ, ENNReal.ofReal (Real.exp (ρ * (pdist (g c') (g c) : ℝ))) *
        ‖(if c' = c then (1 : ℝ) else 0)‖ₑ = 1 := fun c' g => by
    rw [tsum_eq_single c']
    · simp [YMFlow.Lib.LatticeSym.pdist_self']
    · intro c hc; simp [Ne.symm hc]
  have hdiag' : ∀ (c : Link ℤ) (g : Link ℤ → Pt ℤ),
      ∑' c' : Link ℤ, ENNReal.ofReal (Real.exp (ρ * (pdist (g c') (g c) : ℝ))) *
        ‖(if c' = c then (1 : ℝ) else 0)‖ₑ = 1 := fun c g => by
    rw [tsum_eq_single c]
    · simp [YMFlow.Lib.LatticeSym.pdist_self']
    · intro c' hc; simp [hc]
  rw [hsplit]
  refine max_le (iSup_le fun u => ?_) (iSup_le fun c => ?_)
  · rcases u with x | c'
    · refine le_add_left ?_
      calc ∑' c : Link ℤ, ENNReal.ofReal (Real.exp (ρ * (pdist x.1.1 (coarseZ b c.1) : ℝ))) * ‖J x.1 c‖ₑ
          ≤ ∑' c : Link ℤ, ENNReal.ofReal C₀ *
              ENNReal.ofReal (Real.exp (-((c₀ - ρ) * (pdist x.1.1 (coarseZ b c.1) : ℝ)))) :=
            ENNReal.tsum_le_tsum fun c => weight_le hC (hJ x.1 c)
        _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (tsum_coarse_le hb ha _) _
    · exact (le_of_eq (hdiag c' (fun c => coarseZ b c.1))).trans le_self_add
  · rw [ENNReal.summable.tsum_sum ENNReal.summable]
    rw [add_comm (1 : ℝ≥0∞)]
    refine add_le_add ?_ (le_of_eq (hdiag' c (fun c => coarseZ b c.1)))
    calc ∑' x : FineZ b, ENNReal.ofReal (Real.exp (ρ * (pdist x.1.1 (coarseZ b c.1) : ℝ))) * ‖J x.1 c‖ₑ
        ≤ ∑' e : Link ℤ, ENNReal.ofReal (Real.exp (ρ * (pdist e.1 (coarseZ b c.1) : ℝ))) * ‖J e c‖ₑ :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun e : Link ℤ => ENNReal.ofReal (Real.exp (ρ * (pdist e.1 (coarseZ b c.1) : ℝ))) * ‖J e c‖ₑ)
      _ ≤ ∑' e : Link ℤ, ENNReal.ofReal C₀ *
            ENNReal.ofReal (Real.exp (-((c₀ - ρ) * (pdist (coarseZ b c.1) e.1 : ℝ)))) :=
          ENNReal.tsum_le_tsum fun e => by
            rw [YMFlow.Lib.LatticeSym.pdist_comm' (coarseZ b c.1)]
            exact weight_le hC (hJ e c)
      _ = _ := by rw [ENNReal.tsum_mul_left, tsum_ofReal_exp_link ha]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The chain rule with a linear map at a point where the function is only `C^k`. -/
theorem iteratedFDeriv_comp_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {k : ℕ} (hF : ContDiffAt ℝ k F 0) (L : ℝ →L[ℝ] E) :
    iteratedFDeriv ℝ k (F ∘ L) 0 = (iteratedFDeriv ℝ k F 0).compContinuousLinearMap fun _ => L := by
  obtain ⟨u, hu, hFu⟩ := hF.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨v, hvu, hv, h0⟩ := mem_nhds_iff.1 hu
  have hL0 : L 0 ∈ v := by simpa using h0
  have hv' : IsOpen (L ⁻¹' v) := hv.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (hFu.mono hvu) hv.uniqueDiffOn hv'.uniqueDiffOn hL0
    (i := k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k hv' (show (0 : ℝ) ∈ L ⁻¹' v from hL0),
    iteratedFDerivWithin_of_isOpen k hv hL0, L.map_zero] at h
  exact h

/-- The term `t = (x, X)` of `W(exp(sB)) - W(1)`. -/
def phiT (W : LocalTerms N c Cj) (B : Link ℤ →₀ Lie N) (t : Pt ℤ × Finset (Link ℤ)) (s : ℝ) : ℝ :=
  W.a t.2 (translate t.1 (expField (s • (B : Link ℤ → Lie N)))) - W.a t.2 (translate t.1 1)

/-- `B` restricted to the links of `Y`. -/
def BY (B : Link ℤ →₀ Lie N) (Y : Finset (Link ℤ)) : Y → Lie N := fun e => B e.1

/-- The translated term `a_X ∘ θ_x`. -/
def fT (W : LocalTerms N c Cj) (t : Pt ℤ × Finset (Link ℤ)) : Field ℤ (SU N) → ℝ :=
  fun U => W.a t.2 (translate t.1 U)

theorem diff_eq_tsum (W : LocalTerms N c Cj) (B : Link ℤ →₀ Lie N) (s : ℝ) :
    W.diff 1 (expField (s • (B : Link ℤ → Lie N))) = ∑' t, phiT W B t s := rfl

theorem expField_zero_smul (B : Link ℤ →₀ Lie N) :
    expField ((0 : ℝ) • (B : Link ℤ → Lie N)) = 1 := by
  funext e
  simp [expField, YMFlow.Lib.SUChart.expSU_zero']

/-- `M = Σ_{e ∈ supp B} ‖B e‖`. -/
def Mb (B : Link ℤ →₀ Lie N) : ℝ := ∑ e ∈ B.support, ‖B e‖

/-- The number of links of `supp B` in `Y`. -/
def cnt (B : Link ℤ →₀ Lie N) (Y : Finset (Link ℤ)) : ℝ :=
  ∑ e ∈ B.support, if e ∈ Y then (1 : ℝ) else 0

theorem Mb_nonneg (B : Link ℤ →₀ Lie N) : 0 ≤ Mb B :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_BY_le (B : Link ℤ →₀ Lie N) (Y : Finset (Link ℤ)) : ‖BY B Y‖ ≤ Mb B := by
  refine (pi_norm_le_iff_of_nonneg (Mb_nonneg B)).2 fun y => ?_
  by_cases hy : y.1 ∈ B.support
  · exact Finset.single_le_sum (f := fun e => ‖B e‖) (fun _ _ => norm_nonneg _) hy
  · have : B y.1 = 0 := Finsupp.notMem_support_iff.1 hy
    simp only [BY, this, norm_zero]
    exact Mb_nonneg B

theorem cnt_nonneg (B : Link ℤ →₀ Lie N) (Y : Finset (Link ℤ)) : 0 ≤ cnt B Y :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem ldist_comm (e f : Link ℤ) : ldist e f = ldist f e := YMFlow.Lib.LatticeSym.pdist_comm' _ _

/-- `(1 + 2r)^D ≤ n! (4/a)^n e^{a/4} e^{ar/2}`, `n = ⌈D⌉₊`. -/
theorem one_add_rpow_le_exp {a : ℝ} (ha : 0 < a) (D : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (1 + 2 * r) ^ D ≤
      ((⌈D⌉₊.factorial : ℝ) * (4 / a) ^ ⌈D⌉₊ * Real.exp (a / 4)) * Real.exp (a * r / 2) := by
  set n := ⌈D⌉₊
  have hx : 1 ≤ 1 + 2 * r := by linarith
  have h1 : (1 + 2 * r) ^ D ≤ (1 + 2 * r) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil D)
  have hy : 0 ≤ a * (1 + 2 * r) / 4 := by positivity
  have h2 := Real.pow_div_factorial_le_exp (a * (1 + 2 * r) / 4) hy n
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac] at h2
  have h3 : (1 + 2 * r) ^ n = (4 / a) ^ n * (a * (1 + 2 * r) / 4) ^ n := by
    rw [← mul_pow]; congr 1; field_simp
  have h4 : Real.exp (a * (1 + 2 * r) / 4) = Real.exp (a / 4) * Real.exp (a * r / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + 2 * r) ^ D ≤ (1 + 2 * r) ^ n := h1
    _ = (4 / a) ^ n * (a * (1 + 2 * r) / 4) ^ n := h3
    _ ≤ (4 / a) ^ n * (Real.exp (a * (1 + 2 * r) / 4) * n.factorial) := by gcongr
    _ = _ := by rw [h4]; ring

/-- `1/(1 - e^{-a/4}) ≤ 1 + 4/a`. -/
theorem inv_one_sub_exp_le {a : ℝ} (ha : 0 < a) :
    (1 - Real.exp (-(a / 4)))⁻¹ ≤ 1 + 4 / a := by
  have h1 := Real.add_one_le_exp (a / 4)
  have h2 : Real.exp (-(a / 4)) * Real.exp (a / 4) = 1 := by
    rw [← Real.exp_add]; simp
  have hq0 : 0 < Real.exp (-(a / 4)) := Real.exp_pos _
  have hq : Real.exp (-(a / 4)) * (a / 4 + 1) ≤ 1 := by
    calc _ ≤ Real.exp (-(a / 4)) * Real.exp (a / 4) := by gcongr
      _ = 1 := h2
  have hlt : 0 < 1 - Real.exp (-(a / 4)) := by nlinarith
  rw [inv_le_iff_one_le_mul₀ hlt]
  have : (1 + 4 / a) * (1 - Real.exp (-(a / 4))) =
      1 + 4 / a * (1 - Real.exp (-(a / 4)) * (a / 4 + 1)) := by
    field_simp; ring
  rw [this]
  have : 0 ≤ 4 / a * (1 - Real.exp (-(a / 4)) * (a / 4 + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- `∑'` over a subtype is at most `∑'` over the type. -/
theorem tsum_subtype_le' {α : Type} (S : Set α) (f : α → ℝ≥0∞) :
    ∑' t : S, f t ≤ ∑' t, f t := by
  rw [tsum_subtype S f]
  exact ENNReal.tsum_le_tsum fun t => Set.indicator_le_self S f t

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {β : ℝ} (R : WeaklyLocal N β)

/-- Step 3: the geometric series. -/
theorem geom_sum_le {K B a R₀ : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (ha : 0 < a) :
    ∑' r : ℕ, (if R₀ ≤ r then ENNReal.ofReal (K * Real.exp (a * r / 2)) *
        ENNReal.ofReal (B * Real.exp (-(a * r))) else 0) ≤
      ENNReal.ofReal (K * B * Real.exp (-(a * R₀ / 4)) * (1 - Real.exp (-(a / 4)))⁻¹) := by
  set q := Real.exp (-(a / 4))
  set M := K * B * Real.exp (-(a * R₀ / 4))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hM : 0 ≤ M := by positivity
  have hpt : ∀ r : ℕ, (if R₀ ≤ r then ENNReal.ofReal (K * Real.exp (a * r / 2)) *
      ENNReal.ofReal (B * Real.exp (-(a * r))) else 0) ≤ ENNReal.ofReal (M * q ^ r) := by
    intro r
    split_ifs with hr
    · rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e1 : q ^ r = Real.exp (r * (-(a / 4))) := by rw [Real.exp_nat_mul]
      have e2 : K * Real.exp (a * r / 2) * (B * Real.exp (-(a * r))) =
          K * B * Real.exp (-(a * r / 2)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
      rw [e1, e2]
      have e3 : M * Real.exp (r * (-(a / 4))) = K * B * Real.exp (-(a * R₀ / 4) + r * (-(a / 4))) := by
        rw [Real.exp_add]; ring
      rw [e3]
      gcongr
      nlinarith
    · exact zero_le
  refine (ENNReal.tsum_le_tsum hpt).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left M), tsum_mul_left,
    tsum_geometric_of_lt_one hq0 hq1]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open YMFlow
variable {N : ℕ}
attribute [local instance] YMFlow.Lib.Resolvent.normSMulCML

theorem summable_mul_norm2 {β γ : Type} (f : β → ℝ) (g : γ → ℝ) (hf : Summable fun x => ‖f x‖)
    (h1 : Summable fun x => ‖g x‖) : Summable fun z : β × γ => ‖f z.1 * g z.2‖ :=
  Summable.mul_norm hf h1

theorem summable_mul_prod {β : Type} (l : ℕ) (f0 : β → ℝ) (f : Fin l → β → ℝ)
    (hf : Summable fun g => ‖f0 g‖) (h1 : Summable fun gs : Fin l → β => ‖∏ s, f s (gs s)‖) :
    Summable fun z : β × (Fin l → β) => ‖f0 z.1 * ∏ s, f s (z.2 s)‖ :=
  summable_mul_norm2 f0 (fun gs : Fin l → β => ∏ s, f s (gs s)) hf h1

theorem tsum_mul_prod {β : Type} (l : ℕ) (f0 : β → ℝ) (f : Fin l → β → ℝ)
    (hf : Summable fun g => ‖f0 g‖) (h1 : Summable fun gs : Fin l → β => ‖∏ s, f s (gs s)‖) :
    (∑' g, f0 g) * ∑' gs : Fin l → β, ∏ s, f s (gs s) =
      ∑' z : β × (Fin l → β), f0 z.1 * ∏ s, f s (z.2 s) :=
  tsum_mul_tsum_of_summable_norm (f := f0) (g := fun gs : Fin l → β => ∏ s, f s (gs s)) hf h1

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The term `t = (x, X)` of `W(exp(sA)U) - W(U)`. -/
def phi (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N))
    (t : Pt ℤ × Finset (Link ℤ)) (s : ℝ) : ℝ :=
  W.a t.2 (translate t.1 (expMul (s • A) U)) - W.a t.2 (translate t.1 U)

/-- `A` restricted to the links of `Y`. -/
def BY_Image (A : Field ℤ (Lie N)) (Y : Finset (Link ℤ)) : Y → Lie N := fun e => A e.1

theorem diff_eq_tsum_Image (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (A : Field ℤ (Lie N)) (s : ℝ) :
    W.diff U (expMul (s • A) U) = ∑' t, phi W U A t s := rfl

theorem norm_BY_atLink_le (e : Link ℤ) (Y : Lie N) (Z : Finset (Link ℤ)) :
    ‖YMFlow.Lib.Series.BY_Image (atLink e Y) Z‖ ≤ if e ∈ Z then ‖Y‖ else 0 := by
  split_ifs with h
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun f => ?_
    simp only [YMFlow.Lib.Series.BY_Image, atLink]
    by_cases hf : f.1 = e
    · rw [hf, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hf, norm_zero]; exact norm_nonneg _
  · have : YMFlow.Lib.Series.BY_Image (atLink e Y) Z = 0 := by
      funext f
      have hf : f.1 ≠ e := fun hf => h (hf ▸ f.2)
      simp [YMFlow.Lib.Series.BY_Image, atLink, Pi.single_eq_of_ne hf]
    rw [this, norm_zero]

/-- One term: the expansion of `D^m G(1)(B|_Y, …, B|_Y)` over the links of `supp B`. -/
theorem sum_derivForm_eq (G : Field ℤ (SU N) → ℝ) (Y : Finset (Link ℤ)) (B : Link ℤ →₀ Lie N)
    (m : ℕ) :
    ∑ es ∈ Fintype.piFinset (fun _ : Fin m => B.support), derivForm G Y m es (fun i => B (es i)) =
      derivX G Y 1 m (fun _ => BY B Y) := by
  classical
  set P : Link ℤ → (Y → Lie N) := fun e y => if y.1 = e then B e else 0
  have hBY : BY B Y = ∑ e ∈ B.support, P e := by
    funext y
    simp only [Finset.sum_apply, P, BY]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact Finsupp.notMem_support_iff.1 h
  rw [hBY, ContinuousMultilinearMap.map_sum_finset]
  refine Finset.sum_congr rfl fun es _ => ?_
  by_cases h : ∀ i, es i ∈ Y
  · rw [derivForm, dif_pos h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    funext y
    change Pi.single (M := fun _ : Y => Lie N) (⟨es i, h i⟩ : Y) (B (es i)) y = P (es i) y
    simp only [P]
    by_cases hy : y = ⟨es i, h i⟩
    · subst hy
      simp
    · have hy' : y.1 ≠ es i := fun h' => hy (Subtype.ext h')
      simp [hy, hy']
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hP : P (es i) = 0 := by
      funext y
      simp only [P, Pi.zero_apply]
      refine if_neg fun h' => hi ?_
      rw [← h']
      exact y.2
    rw [derivForm, dif_neg (by push Not; exact ⟨i, hi⟩),
      ContinuousMultilinearMap.map_coord_zero (derivX G Y 1 m) (m := fun i => P (es i)) i hP]
    rfl

theorem taylorCoeff_diff_zero (W : LocalAction N c Cj) (B : Link ℤ →₀ Lie N) :
    taylorCoeff 0 (fun s : ℝ => W.diff 1 (expField (s • (B : Link ℤ → Lie N)))) = 0 := by
  have h : ∀ t, phiT W.toLocalTerms B t 0 = 0 := fun t => by
    unfold phiT
    rw [expField_zero_smul, sub_self]
  simp [taylorCoeff, diff_eq_tsum, h]

theorem evalFin_zero {l : ℕ} (A : Fin l → (Link ℤ →₀ Lie N)) : (0 : Form N l).evalFin A = 0 := by
  simp [Form.evalFin]

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Finset
open scoped Nat
variable {Ω : Type} (Ex : (Ω → ℝ) → ℝ) (Y : ℕ → Ω → ℝ)

/-- The coefficient `μ_k` of `s^k` in `E[exp(-Σ_j s^j Y_j)]`. -/
def muC (k : ℕ) : ℝ :=
  ∑ v ∈ range (k + 1), ((-1) ^ v / (v ! : ℝ)) *
    sumCompositions v k (fun js => Ex fun ω => ∏ i, Y (js i) ω)

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open Finset
open scoped Nat

theorem sum_range_Icc (F : ℕ → ℝ) (n : ℕ) : ∑ m ∈ range (n + 1), F m = F 0 + ∑ m ∈ Icc 1 n, F m := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  congr 1

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

variable {N : ℕ} {ε : ℝ}

/-- `y ↦ [g + b y]` is injective on the coarse torus. -/
theorem coarse_injective (K : Construction N ε) (Lc : ℕ+) (g : Link ℤ) :
    Function.Injective fun y : Pt (Torus Lc) =>
      projLink (K.fineSide Lc) (g.1 + coarseZ K.b (liftPt y), g.2) := by
  intro y y' h
  have h1 := congrArg Prod.fst h
  funext k
  have h2 := congrFun h1 k
  simp only [projLink, proj, Pi.add_apply, coarseZ, liftPt] at h2
  have hb : (K.b : ℤ) ≠ 0 := by have := K.three_le_b; omega
  have hfs : ((K.fineSide Lc : ℕ) : ℤ) = (K.b : ℤ) * (Lc : ℕ) := by
    simp [Construction.fineSide]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hfs] at h2
  have h3 : (K.b : ℤ) * (Lc : ℕ) ∣ (K.b : ℤ) * (((y' k).val : ℤ) - (y k).val) := by
    have e : g.1 k + (K.b : ℤ) * ((y' k).val : ℤ) - (g.1 k + (K.b : ℤ) * ((y k).val : ℤ)) =
        (K.b : ℤ) * (((y' k).val : ℤ) - (y k).val) := by ring
    rwa [e] at h2
  have h4 := Int.dvd_of_mul_dvd_mul_left hb h3
  have hv : (y k).val < (Lc : ℕ) := ZMod.val_lt (y k)
  have hv' : (y' k).val < (Lc : ℕ) := ZMod.val_lt (y' k)
  have h5 : ((y' k).val : ℤ) - (y k).val = 0 :=
    Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> omega)
  have h6 : (y k).val = (y' k).val := by omega
  exact ZMod.val_injective _ h6

end YMFlow.Lib.Series

namespace YMFlow.Lib.Series

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem card_box (e : Link ℤ) (d : ℕ) : ((YMFlow.Lib.Gaussian.box e d).card : ℝ) = 4 * (1 + 2 * (d : ℝ)) ^ (4 : ℝ) := by
  have h : ∀ k : Dir, (Finset.Icc (e.1 k - d) (e.1 k + d)).card = 2 * d + 1 := by
    intro k
    rw [Int.card_Icc]
    omega
  simp only [YMFlow.Lib.Gaussian.box, Finset.card_product, Fintype.card_piFinset, h, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast
  ring

/-- The constant of the sum over the links. -/
def Sρ (ρ : ℝ) : ℝ :=
  (⌈(4 : ℝ)⌉₊.factorial : ℝ) * (4 / ρ) ^ ⌈(4 : ℝ)⌉₊ * Real.exp (ρ / 4) * 4 *
    Real.exp (-(ρ * 0 / 4)) * (1 - Real.exp (-(ρ / 4)))⁻¹

end YMFlow.Lib.Series
