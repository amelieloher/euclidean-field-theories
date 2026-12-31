module

public import SigmaModel.Statements.Cost.Labels
public import SigmaModel.Proofs.Cost.LabelOne.PlaneBound
public import SigmaModel.Proofs.Cost.LabelOne.Hat
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Loc.Reflection.Density

/-! CostLabelOneCopy, L4814–L4824 and L4876–L4913:
the one-label graph test for the copied rotation field. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostLabelOne

open FormCalc CostTuples CostBudget

private theorem cell_eq_resampling {φ : ℝ → ℝ} {L l : ℕ}
    {t : ℕ → ℕ} [∀ i, NeZero (t i)] (y : (rectChain t t).Grp (0 + l)) :
    cell φ L t l y = (rectChain t t).liftResamplingSites
      (fun _ => ordinaryGrid φ L) l {y} := by
  classical
  ext x
  rw [mem_cell]
  simp [TorusChain.liftResamplingSites]

private theorem inner_subset {R : ℕ} (a : Site R R) (u w : ℕ) :
    square (a + ((w : ZMod R), (w : ZMod R))) (u - 2 * w) ⊆ square a u := by
  intro x hx
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  rw [show a + ((w : ZMod R), (w : ZMod R)) = squareCorner a w w from rfl,
    squareCorner_add]
  exact mem_square_coords.mpr ⟨_, by omega, _, by omega, rfl⟩

private theorem norm_mono {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {q q' : ℝ} (hq : q ≤ q')
    (hf : MemLp f (ENNReal.ofReal q') μ) :
    lpNorm f (ENNReal.ofReal q) μ ≤ lpNorm f (ENNReal.ofReal q') μ := by
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hq))

private theorem avg_neg {n R : ℕ} (β : ℝ) (D : Finset (Site R R))
    (f : Config (Site R R) n → ℝ) :
    liftExteriorAvg β D (-f) = -liftExteriorAvg β D f := by
  funext η
  simp [liftExteriorAvg, Pi.neg_apply, integral_neg]

private theorem hat_zero {X : TorusChain} {n J : ℕ} (g : ℕ → StepGrid) (b : ℕ → ℝ) :
    X.liftHat g b (0 : X.LocHistory J n → ℝ) = 0 := by
  funext η
  simp [TorusChain.liftHat]

private theorem pairing_congr {n R : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site R R)) (v : Config (Site R R) n → ℝ)
    (U U' V : Config (Site R R) n → Idx (Site R R) n 1 → ℝ)
    (he : U =ᵐ[torusLaw β R R n] U') : costBoxPairing β Q v U V = costBoxPairing β Q v U' V := by
  unfold costBoxPairing
  apply integral_congr_ae
  filter_upwards [CostBudget.ae_glue (Q := Q) hn he] with η hη
  have hcls : boxCls β Q U η = boxCls β Q U' η := by
    apply CostBudget.cls_congr_ae
    filter_upwards [hη] with q hq
    unfold boxArr
    rw [hq]
  rw [hcls]

variable {n L J k : ℕ} {φ : ℝ → ℝ} {t : ℕ → ℕ} [∀ i, NeZero (t i)]
  {β p m q C : ℝ} {Q : Finset (Site (t 0) (t 0))}

local notation "g" => (fun _ : ℕ => ordinaryGrid φ L)
local notation "Ω" => Config (Site (t 0) (t 0)) n
local notation "Λ" => LiftLabel (Site (t (0 + k)) (t (0 + k))) n
local notation "ν" => torusLaw β (t 0) (t 0) n

private noncomputable def planeData (hn : 3 ≤ n) (hm : 1 < m) (hmp : m < p)
    (hq : 2 * coefficientOrder p m ≤ q)
    (hX : (rectChain t t).IsCompatible g J) (A b : ℕ → ℝ)
    (hreg : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    (hc : 0 ≤ C) (F : Λ → (rectChain t t).LocHistory J n → ℝ)
    (hF : ∀ α, Measurable (F α) ∧ MemLp (F α) (ENNReal.ofReal q)
      ((rectChain t t).locHistoryLaw g b β J))
    (hsupp : ∀ α, ¬ cell φ L t k α.1 ⊆ Q → F α = 0)
    (hdec : ∀ l ≤ k, ∀ (y : (rectChain t t).Grp (0 + l)) α,
      eLpNorm ((rectChain t t).liftHat g b (F α) -
        liftExteriorAvg β (cell φ L t l y) ((rectChain t t).liftHat g b (F α)))
        (ENNReal.ofReal (coefficientOrder p m)) ν ≤
      ENNReal.ofReal (C * (1 + ((k - l : ℕ) : ℝ)) ^ (-(3 : ℝ))) *
        eLpNorm (F α) (ENNReal.ofReal (2 * coefficientOrder p m))
          ((rectChain t t).locHistoryLaw g b β J))
    (τ : Bg.RotPlane n) : PlaneData n L J k φ t β p m Q C := by
  let μ := (rectChain t t).locHistoryLaw (n := n) g b β J
  have hn0 : 0 < n := by omega
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J
    (rectChain t t) hX hreg).1
  let α (x : Site (t 0) (t 0)) : Λ := ((rectChain t t).liftAncestor g 0 k x, τ)
  let z (x : Site (t 0) (t 0)) := (rectChain t t).liftHat g b (F (α x))
  let N (x : Site (t 0) (t 0)) := lpNorm (F (α x)) (ENNReal.ofReal q) μ
  have hmarg := LocReflectionProof.rectangular_marginal_zero t t g b β hn0
  have h1 : 1 ≤ coefficientOrder p m := by linarith [coefficientOrder_ge hm hmp]
  have hq1 : coefficientOrder p m ≤ q := by linarith
  have hf (x : Site (t 0) (t 0)) : MemLp (F (α x)) (ENNReal.ofReal (coefficientOrder p m)) μ :=
    (hF _).2.mono_exponent (ENNReal.ofReal_le_ofReal hq1)
  have hhat (x : Site (t 0) (t 0)) := Tools.liftHat_memLp (rectChain t t) g b A
    (by omega : 2 ≤ n) β hreg _ h1 (F (α x)) (hf x)
  simp only [hmarg] at hhat
  refine ⟨fun x => -z x, N, fun _ => lpNorm_nonneg, ?_, ?_, ?_, ?_⟩
  · intro x
    have hmz := measurable_liftHat (rectChain t t) g b A (by omega : 2 ≤ n) β hreg
      (F (α x)) (hF _).1
    refine ⟨hmz.neg, (hhat x).1.neg, ?_⟩
    rw [lpNorm_neg, ← toReal_eLpNorm]
    exact (ENNReal.toReal_mono (hf x).eLpNorm_ne_top (hhat x).2).trans (norm_mono hq1 (hF _).2)
  · intro x y hxy
    simp [z, α, hxy]
  · intro x hx
    have hzero := hsupp (α x) hx
    change -(rectChain t t).liftHat g b (F (α x)) = 0
    rw [hzero, hat_zero, neg_zero]
  · intro l hl x
    have hb := hdec l hl ((rectChain t t).liftAncestor g 0 l x) (α x)
    have hnorm : (1 + ((k - l : ℕ) : ℝ)) ^ (-(3 : ℝ)) =
        (1 + ((k - l : ℕ) : ℝ))⁻¹ ^ 3 := by
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, inv_pow]
    rw [hnorm] at hb
    have he : -(z x) - liftExteriorAvg β
        (cell φ L t l ((rectChain t t).liftAncestor g 0 l x)) (-z x) =
          -(z x - liftExteriorAvg β (cell φ L t l
            ((rectChain t t).liftAncestor g 0 l x)) (z x)) := by
      rw [avg_neg]
      abel
    rw [he, lpNorm_neg]
    have hfin := ((hF (α x)).2.mono_exponent (ENNReal.ofReal_le_ofReal hq)).eLpNorm_ne_top
    have hbd := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), toReal_eLpNorm] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (norm_mono hq (hF _).2) (by positivity))

/-- Assemble the coordinate planes after the common history and scale bounds are supplied. -/
private theorem copy_bound
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hR : 3 ≤ t 0) (hβ : 0 < β)
    {r : ℝ} (hr : 0 < r) (S : OneTest n (t 0) β r m Q)
    (hm : 1 < m) (hmp : m < p) (hq : 2 * coefficientOrder p m ≤ q) (hC : 0 ≤ C)
    (hX : (rectChain t t).IsCompatible g J) (hk : k ≤ J) (A b : ℕ → ℝ)
    (hreg : ∀ i < J, (g i).IsRegular A ∧ 0 < b i)
    (B : ℕ → ℝ) (hB : ∀ l ≤ k, 1 ≤ B l)
    (hrem : ∀ l ≤ k, IsRemaining n β ((L : ℝ) ^ l) (B l)) (h0 : B 0 = β)
    (h : ℕ → ℝ) (hh : ∀ l ≤ k, 0 < h l ∧ h l ≤ r) (hDiv : ∀ l ≤ k, L ^ l ∣ t 0)
    (htrace : ∀ l ≤ k, ∀ o : Site (t 0) (t 0),
      eLpNorm (traceRatio (n := n) β (h l) o (L ^ l)) (ENNReal.ofReal p) ν ≤
        ENNReal.ofReal (2 * (B l / β)))
    (F : Λ → (rectChain t t).LocHistory J n → ℝ)
    (hF : ∀ α, Measurable (F α) ∧ MemLp (F α) (ENNReal.ofReal q)
      ((rectChain t t).locHistoryLaw g b β J))
    (hsupp : ∀ α, ¬ cell φ L t k α.1 ⊆ Q → F α = 0)
    (hdec : ∀ l ≤ k, ∀ (y : (rectChain t t).Grp (0 + l)) α,
      eLpNorm ((rectChain t t).liftHat g b (F α) -
        liftExteriorAvg β (cell φ L t l y) ((rectChain t t).liftHat g b (F α)))
        (ENNReal.ofReal (coefficientOrder p m)) ν ≤
      ENNReal.ofReal (C * (1 + ((k - l : ℕ) : ℝ)) ^ (-(3 : ℝ))) *
        eLpNorm (F α) (ENNReal.ofReal (2 * coefficientOrder p m))
          ((rectChain t t).locHistoryLaw g b β J)) :
    let U := fun η I => (rectChain t t).liftHat g b
      (fun ω => costOneAction ((rectChain t t).liftCopy g 0 k)
        (fun α => F α ω) (ω 0) I) η
    |costBoxPairing β Q S.v U S.V| ≤
      (Fintype.card (Bg.RotPlane n) : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1)) *
        scaleConstant n L * (1 + 10 * C) * (L : ℝ) ^ k * Real.sqrt (B k / β) *
          Bg.MixedNorm.squareNorm ((rectChain t t).locHistoryLaw g b β J) q F := by
  classical
  intro U
  let μ := (rectChain t t).locHistoryLaw (n := n) g b β J
  have hn0 : 0 < n := by omega
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J
    (rectChain t t) hX hreg).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn0 β (t 0) (t 0)
  let data (τ : Bg.RotPlane n) : PlaneData n L J k φ t β p m Q C :=
    planeData hn hm hmp hq hX A b hreg hC F hF hsupp hdec τ
  have hplane (τ : Bg.RotPlane n) := plane_bound (data τ) hC hn hL hR
    hβ hr hX hk hm hmp S τ B hB hrem h0 h hh hDiv htrace
  let normF := Bg.MixedNorm.squareNorm μ q F
  have hN (τ : Bg.RotPlane n) (x : Site (t 0) (t 0)) :
      (data τ).N x = lpNorm (F ((rectChain t t).liftAncestor g 0 k x, τ))
        (ENNReal.ofReal q) μ := rfl
  have hcount (τ : Bg.RotPlane n) : Real.sqrt (∑ x, (data τ).N x ^ 2) ≤
      (L : ℝ) ^ k * normF := by
    simp_rw [hN]
    rw [LiftBandFine.sum_ancestor (by omega : 0 < L) hX 0 k (by omega)
      (fun y => lpNorm (F (y, τ)) (ENNReal.ofReal q) μ ^ 2),
      mul_comm 2 k, pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold normF Bg.MixedNorm.squareNorm
    apply Real.sqrt_le_sqrt
    conv_rhs => rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun y _ =>
      Finset.single_le_sum (f := fun σ : Bg.RotPlane n =>
        lpNorm (F (y, σ)) (ENNReal.ofReal q) μ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ τ)
  let Uτ (τ : Bg.RotPlane n) := planeField τ (data τ).f
  have hUτ (τ : Bg.RotPlane n) : Measurable (Uτ τ) :=
    planeField_measurable τ _ (fun x => ((data τ).moment x).1)
  have hUL (τ : Bg.RotPlane n) : MemLp (fun η => arr (Uτ τ η)) 2 ν :=
    planeField_memLp τ _ (fun x => ((data τ).moment x).2.1.mono_exponent (by
      calc
        (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        _ ≤ _ := ENNReal.ofReal_le_ofReal (coefficientOrder_ge hm hmp)))
  have hFint (α : Λ) : Integrable (F α) μ :=
    ((hF α).2.mono_exponent (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal q by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [coefficientOrder_ge hm hmp]))).integrable
      (by norm_num)
  have hEq := hat_copy g b β A (by omega : 2 ≤ n) hreg k F hFint
  rw [LocReflectionProof.rectangular_marginal_zero t t g b β hn0] at hEq
  have hf (τ : Bg.RotPlane n) :
      (data τ).f = fun x η =>
        -(rectChain t t).liftHat g b (F ((rectChain t t).liftAncestor g 0 k x, τ)) η := rfl
  have hEq' : U =ᵐ[ν] (fun η I => ∑ τ, Uτ τ η I) := by
    simpa only [U, Uτ, hf] using hEq
  rw [pairing_congr hn0 β Q S.v U _ S.V hEq']
  apply (S.sum_pair hn0 Uτ hUτ hUL).trans
  calc
    _ ≤ ∑ τ : Bg.RotPlane n, Real.sqrt (2 * ((n : ℝ) - 1)) * scaleConstant n L *
        (1 + 10 * C) * Real.sqrt (B k / β) * ((L : ℝ) ^ k * normF) := by
      exact Finset.sum_le_sum fun τ _ => (hplane τ).trans
        (mul_le_mul_of_nonneg_left (hcount τ) (by
          have hs0 : 0 ≤ scaleConstant n L := Real.sqrt_nonneg _
          positivity))
    _ = _ := by simp [normF, Finset.sum_const, nsmul_eq_mul]; ring

end SigmaModel.CostLabelOne

namespace SigmaModel

open FormCalc CostLabelOne

theorem CostLabelOneCopy.proof_of (hRes : LiftResample.Stmt) : CostLabelOneCopy.Stmt := by
  classical
  intro n hn φ Ag Fclass hbump
  obtain ⟨L₀, hL₀⟩ := hRes n hn φ Ag Fclass hbump
  refine ⟨max 2 L₀, le_max_left _ _, ?_⟩
  intro L _ hLmax hdy K A σ hreg P D H M₀ p p₀ hA hP hH hM₀ hp hp₀ m hm hmp
  have hL : 2 ≤ L := (le_max_left _ _).trans hLmax
  let q₁ := coefficientOrder p m
  have hq₁ : 2 ≤ q₁ := coefficientOrder_ge hm hmp
  obtain ⟨C, Pmin, hC, hPmin, hR⟩ := hL₀ L hL
    ((le_max_right _ _).trans hLmax) hdy K A σ hreg P D H M₀ hP hH hM₀ q₁ 3 hq₁ (by norm_num)
  refine ⟨2 * q₁, by linarith, ?_⟩
  intro q hq
  let C' := (Fintype.card (Bg.RotPlane n) : ℝ) * Real.sqrt (2 * ((n : ℝ) - 1)) *
    scaleConstant n L * (1 + 10 * C)
  refine ⟨C', Pmin, ?_, hPmin, ?_⟩
  · have hs : 0 ≤ scaleConstant n L := Real.sqrt_nonneg _
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : 0 ≤ (n : ℝ) - 1 := by linarith
    dsimp [C']
    positivity
  · intro Pper hPper
    obtain ⟨B₀, hB₀, hRes'⟩ := hR Pper hPper
    refine ⟨max 2 B₀, by have := le_max_left 2 B₀; linarith, ?_⟩
    intro s β b B Y κ Cf J t _ hform hκ hfree X j m₀ k hkm hbig hHist hmargin hpast
    have hn0 : 0 < n := by omega
    have hLreal : 1 ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    have hj : m₀ < j := hmargin.1
    have hjN : j ≤ s.N := hmargin.2.1
    have hJ : J ≤ s.N := hHist.2.1.le
    have hmJ : m₀ < J := hHist.2.2.2.2.1
    have hsc := hHist.1
    have hβ : 0 < β := by linarith [hsc.2.1]
    have hk : k ≤ J := by omega
    have hX : X.IsCompatible K.grid J := hHist.2.1.compatible
    have hGrid := hreg.2.1
    have hX' : X.IsCompatible (fun _ => ordinaryGrid φ L) J := by rwa [hGrid] at hX
    have hsL : s.L = L := congrArg StepScales.L hsc.1
    have hsH : s.H = H := congrArg StepScales.H hsc.1
    have hSteps := (Tools.chainSetup hn hL hsL (by rwa [hsH]) hJ
      (fun i hi => (hsc.2.2.2 i (hi.trans hJ)).1) hX
      (fun i _ => by rw [hGrid]; exact hreg.1)).steps
    have hSteps' : ∀ i < J, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b i := by
      simpa [hGrid] using hSteps
    have hrem (l : ℕ) (hl : l ≤ j) := (hsc.2.2.2 l (hl.trans hjN)).2.1
    have hBj : 2 ≤ B j := (le_max_left _ _).trans hbig
    have hBlarge (l : ℕ) (hl : l ≤ j) : B j ≤ B l :=
      remaining_le hn (hrem l hl) (hrem j le_rfl) (pow_le_pow_right₀ hLreal hl)
    have hB (l : ℕ) (hl : l ≤ j) : 1 ≤ B l := by linarith [hBlarge l hl]
    have hB0 : B 0 = β := by
      apply isRemaining_unique hn (hrem 0 (Nat.zero_le _))
      simp only [pow_zero, IsRemaining, Real.log_one, sub_zero, le_refl, true_and]
      exact ⟨(hrem 0 (Nat.zero_le _)).2.1, (hrem 0 (Nat.zero_le _)).2.1, trivial⟩
    have hmarg := LocReflectionProof.rectangular_marginal_zero t t K.grid b β hn0
    have hres := hRes' s β b B Y κ Cf J m₀ t t hform hκ hfree hHist
      ((le_max_right _ _).trans (hbig.trans (hBlarge m₀ hj.le)))
    intro a r hr Q w inner μ ν Λ copy v hv F hF hSupp V dV hV hdV hGraph hNorm U
    have hQ : inner ⊆ Q := inner_subset a (L ^ j) w
    have hsup (α : Λ) : ¬ cell φ L t k α.1 ⊆ Q → F α = 0 := by
      intro hbad
      funext ω
      by_contra hh
      apply hbad
      have hsub := hSupp α ω hh
      rw [hGrid] at hsub
      rw [cell_eq_resampling]
      exact hsub.trans hQ
    have hμ : IsProbabilityMeasure μ :=
      (LocHistoryMarginals.proof n hn K.grid Ag b β J X hX hSteps).1
    let : IsProbabilityMeasure μ := hμ
    let : IsProbabilityMeasure ν := isProbabilityMeasure_torusLaw hn0 β (t 0) (t 0)
    let S : OneTest n (t 0) β r m Q := ⟨v, hv, V, dV, hV, hdV, hGraph, hNorm⟩
    have hresB (l : ℕ) (hl : l ≤ k) (y : X.Grp (0 + l)) (α : Λ) :
        eLpNorm (X.liftHat K.grid b (F α) - liftExteriorAvg β (cell φ L t l y)
            (X.liftHat K.grid b (F α))) (ENNReal.ofReal q₁) ν ≤
          ENNReal.ofReal (C * (1 + ((k - l : ℕ) : ℝ)) ^ (-(3 : ℝ))) *
            eLpNorm (F α) (ENNReal.ofReal (2 * q₁)) μ := by
      have h := hres l k hl hkm {y} (by simp) (F α) (hF α).1
        ((hF α).2.mono_exponent (ENNReal.ofReal_le_ofReal hq))
      have hb := h.2
      rw [hmarg] at hb
      rw [cell_eq_resampling, ← hGrid]
      exact hb
    let hl (l : ℕ) := (L : ℝ) ^ l * B l ^ (-p₀)
    have hh (l : ℕ) (h : l ≤ k) : 0 < hl l ∧ hl l ≤ r := by
      have hBl := hB l (by omega)
      have hpow : B l ^ (-p₀) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hBl (by linarith)
      refine ⟨by dsimp [hl]; positivity, ?_⟩
      calc
        hl l ≤ (L : ℝ) ^ l := by
          dsimp [hl]
          simpa using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (L : ℝ) ^ l)
        _ ≤ (L : ℝ) ^ k := pow_le_pow_right₀ hLreal h
        _ ≤ r := hr
    have hDiv (l : ℕ) (h : l ≤ k) : L ^ l ∣ t 0 :=
      (pow_dvd_pow L (by omega : l ≤ j)).trans hmargin.2.2.1
    have htrace (l : ℕ) (h : l ≤ k) (o : Site (t 0) (t 0)) :
        eLpNorm (traceRatio (n := n) β (hl l) o (L ^ l)) (ENNReal.ofReal p) ν ≤
          ENNReal.ofReal (2 * (B l / β)) :=
      (hpast l (by omega)).2 (t 0) hHist.2.2.1 (hDiv l h) o
    have hr0 : 0 < r := (pow_pos (by positivity : 0 < (L : ℝ)) k).trans_le hr
    have hF' : ∀ α, Measurable (F α) ∧ MemLp (F α) (ENNReal.ofReal q)
        (X.locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) := by
      intro α
      rw [← hGrid]
      exact ⟨(hF α).1.1, (hF α).2⟩
    have hdec' : ∀ l ≤ k, ∀ (y : X.Grp (0 + l)) (α : Λ),
        eLpNorm (X.liftHat (fun _ => ordinaryGrid φ L) b (F α) -
          liftExteriorAvg β (cell φ L t l y)
            (X.liftHat (fun _ => ordinaryGrid φ L) b (F α))) (ENNReal.ofReal q₁) ν ≤
          ENNReal.ofReal (C * (1 + ((k - l : ℕ) : ℝ)) ^ (-(3 : ℝ))) *
            eLpNorm (F α) (ENNReal.ofReal (2 * q₁))
              (X.locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) := by
      rw [← hGrid]
      exact hresB
    have hb := copy_bound hn hL hHist.2.2.1 hβ hr0 S hm hmp hq hC.le hX' hk Ag b hSteps'
      B (fun l h => hB l (by omega)) (fun l h => hrem l (by omega))
      hB0 hl hh hDiv htrace F hF' hsup hdec'
    simpa only [C', U, copy, μ, ← hGrid, S] using hb

end SigmaModel
