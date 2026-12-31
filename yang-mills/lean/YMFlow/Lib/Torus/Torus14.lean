module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Heat
public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.LatticeSym.LatticeSym04
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Torus.Torus10
public import YMFlow.Lib.Torus.Torus12

/-!
# YMFlow.Lib.Torus.Torus14

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Vertices.HaarUniq`
- `YMFlow.M2.Proofs.Vertices.NormG`
- `YMFlow.M2.Proofs.Vertices.NormG2`
- `YMFlow.M2.Proofs.Vertices.Norm`
- `YMFlow.M2.Proofs.LaplaceAsymp.Hyp3`
- `YMFlow.M2.Proofs.FormalTorus.TB.Per`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow MeasureTheory Set Filter Topology
variable {N : ℕ}

/-- The Taylor coefficients of `lu` do not depend on the chart. -/
theorem luK_eq (H H' : HaarChart N) (d : ℕ) (α : Fin d → LieIdx N) :
    luK (logUpsilonNeg H) d α = luK (logUpsilonNeg H') d α := by
  unfold luK
  congr 1
  have hc : Continuous (fun t : Fin d → ℝ => ∑ i, t i • lieBasis N (α i)) := by fun_prop
  have h0 : (fun t : Fin d → ℝ => ∑ i, t i • lieBasis N (α i)) 0 ∈ Metric.ball (0 : Lie N) (min H.r H'.r) := by
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    exact Metric.mem_ball_self (lt_min H.r_pos H'.r_pos)
  have hev : (fun t : Fin d → ℝ => logUpsilonNeg H (∑ i, t i • lieBasis N (α i))) =ᶠ[𝓝 0]
      (fun t : Fin d → ℝ => logUpsilonNeg H' (∑ i, t i • lieBasis N (α i))) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds h0)] with t ht
    exact lu_eqOn H H' ht
  rw [(hev.iteratedFDeriv ℝ d).eq_of_nhds]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
open scoped ENNReal NNReal
variable {N : ℕ} {ε : ℝ}

/-- The side `b` as a positive natural number. -/
def bP (K : Construction N ε) : ℕ+ := ⟨K.b, by have := K.three_le_b; omega⟩

theorem bP_eq (K : Construction N ε) : ((bP K : ℕ)) = K.b * ((1 : ℕ+) : ℕ) := by simp [bP]

/-- The translation by `b v` of the fine slots, by `v` of the coarse slots. -/
def shB (K : Construction N ε) (v : Pt ℤ) : FineZ K.b ⊕ Link ℤ → FineZ K.b ⊕ Link ℤ :=
  slotShift K.b 1 (bP K) ⟨1, bP_eq K⟩ v

theorem taylorKernel_gZ_shift (K : Construction N ε) (v : Pt ℤ) (f : Link ℤ) {d : ℕ}
    (s : Fin d → MSlot (FineZ K.b) (Link ℤ) N) :
    taylorKernel (gZ K (coarseShift 1 v f)) d (fun k => (shB K v (s k).1, (s k).2)) =
      taylorKernel (gZ K f) d s :=
  taylorKernel_comp (shB K v) (slotShift_injective _ _ _ _ v) (gZ K f) _
    (fun X => gZ_shift K (bP_eq K) v f X) s

theorem coarseShift_one_zero (y : Pt ℤ) (μ : Dir) : coarseShift 1 y ((0 : Pt ℤ), μ) = (y, μ) := by
  simp [coarseShift]

/-- A bound of the kernels of `g_f`. -/
def boundM (K : Construction N ε) (d : ℕ) : ℝ :=
  ∑ μ : Dir, ∑ s ∈ Fintype.piFinset (fun _ : Fin d =>
    nearZ K ((0 : Pt ℤ), μ) ×ˢ (Finset.univ : Finset (LieIdx N))), |taylorKernel (gZ K ((0 : Pt ℤ), μ)) d s|

theorem boundM_nonneg (K : Construction N ε) (d : ℕ) : 0 ≤ boundM (N := N) K d :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem dep_of_ne (K : Construction N ε) (f : Link ℤ) {d : ℕ} (s : Fin d → MSlot (FineZ K.b) (Link ℤ) N)
    (h : taylorKernel (gZ K f) d s ≠ 0) (k : Fin d) : (s k).1 ∈ YMFlow.Lib.Taylor.depZ K f :=
  YMFlow.Lib.Taylor.mem_of_taylorKernel_ne_zero _ (YMFlow.Lib.Taylor.depZ K f) (fun X Y h => YMFlow.Lib.Taylor.gZ_dep K f X Y h) s h k

theorem abs_taylorKernel_gZ_le (K : Construction N ε) (f : Link ℤ) {d : ℕ}
    (s : Fin d → MSlot (FineZ K.b) (Link ℤ) N) : |taylorKernel (gZ K f) d s| ≤ boundM K d := by
  classical
  obtain ⟨y, μ⟩ := f
  let s0 : Fin d → MSlot (FineZ K.b) (Link ℤ) N := fun k => (shB K (-y) (s k).1, (s k).2)
  have h1 : taylorKernel (gZ K (y, μ)) d s = taylorKernel (gZ K ((0 : Pt ℤ), μ)) d s0 := by
    have := taylorKernel_gZ_shift K y ((0 : Pt ℤ), μ) s0
    rw [coarseShift_one_zero] at this
    simp only [s0, shB, slotShift_neg'] at this
    exact this
  rw [h1]
  by_cases h0 : taylorKernel (gZ K ((0 : Pt ℤ), μ)) d s0 = 0
  · rw [h0, abs_zero]; exact boundM_nonneg K d
  · have hmem : s0 ∈ Fintype.piFinset (fun _ : Fin d =>
        nearZ K ((0 : Pt ℤ), μ) ×ˢ (Finset.univ : Finset (LieIdx N))) :=
      Fintype.mem_piFinset.2 fun k => Finset.mem_product.2
        ⟨mem_nearZ_of_depZ K _ _ (dep_of_ne K _ s0 h0 k), Finset.mem_univ _⟩
    calc _ ≤ ∑ s ∈ Fintype.piFinset (fun _ : Fin d =>
          nearZ K ((0 : Pt ℤ), μ) ×ˢ (Finset.univ : Finset (LieIdx N))),
            |taylorKernel (gZ K ((0 : Pt ℤ), μ)) d s| :=
          Finset.single_le_sum (f := fun s => |taylorKernel (gZ K ((0 : Pt ℤ), μ)) d s|)
            (fun _ _ => abs_nonneg _) hmem
      _ ≤ boundM K d := Finset.single_le_sum (f := fun μ : Dir => ∑ s ∈ Fintype.piFinset (fun _ : Fin d =>
          nearZ K ((0 : Pt ℤ), μ) ×ˢ (Finset.univ : Finset (LieIdx N))),
            |taylorKernel (gZ K ((0 : Pt ℤ), μ)) d s|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ μ)

/-- The coarse links near a slot. -/
def cand (K : Construction N ε) : FineZ K.b ⊕ Link ℤ → Finset (Link ℤ)
  | Sum.inr c => {c}
  | Sum.inl y => Fintype.piFinset (fun k => Finset.Icc (y.1.1 k / K.b - K.R₀ - 1) (y.1.1 k / K.b + K.R₀ + 1)) ×ˢ
      Finset.univ

theorem mem_cand (K : Construction N ε) (f : Link ℤ) (x : FineZ K.b ⊕ Link ℤ) (hx : x ∈ YMFlow.Lib.Taylor.depZ K f) :
    f ∈ cand K x := by
  rcases hx with rfl | ⟨y, rfl, hy⟩
  · simp [cand]
  · simp only [cand, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true]
    intro k
    have h1 := YMFlow.Lib.Taylor.abs_le_of_pdist_zero hy k
    rw [Pi.sub_apply, abs_le] at h1
    simp only [coarseZ] at h1
    push_cast at h1
    have hb : (0 : ℤ) < K.b := by have := K.three_le_b; omega
    have e1 := Int.ediv_mul_le (y.1.1 k) (ne_of_gt hb)
    have e2 := Int.lt_ediv_add_one_mul_self (y.1.1 k) hb
    constructor
    · by_contra hlt
      push Not at hlt
      have : (f.1 k + 1) * (K.b : ℤ) ≤ (y.1.1 k / K.b - K.R₀) * K.b :=
        mul_le_mul_of_nonneg_right (by omega) hb.le
      nlinarith
    · by_contra hlt
      push Not at hlt
      have : (y.1.1 k / K.b + K.R₀ + 1) * (K.b : ℤ) ≤ f.1 k * K.b :=
        mul_le_mul_of_nonneg_right (by omega) hb.le
      nlinarith

theorem card_cand_le (K : Construction N ε) (x : FineZ K.b ⊕ Link ℤ) :
    (cand K x).card ≤ (2 * K.R₀ + 3) ^ 4 * 4 := by
  rcases x with y | c
  · simp only [cand, Finset.card_product, Fintype.card_piFinset, Int.card_Icc, Finset.card_univ]
    have : ∀ k, (y.1.1 k / K.b + K.R₀ + 1 + 1 - (y.1.1 k / K.b - K.R₀ - 1)).toNat = 2 * K.R₀ + 3 :=
      fun k => by omega
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  · simp only [cand, Finset.card_singleton]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)

theorem card_nearZ_le (K : Construction N ε) (f : Link ℤ) :
    (nearZ K f).card ≤ (2 * (K.R₀ * K.b) + 1) ^ 4 * 4 + 1 := by
  unfold nearZ
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_singleton, Finset.card_map]
  refine Nat.add_le_add_right ((Finset.card_subtype _ _).trans_le ((Finset.card_filter_le _ _).trans (le_of_eq ?_))) 1
  simp only [Finset.card_product, Fintype.card_piFinset, Int.card_Icc, Finset.card_univ]
  have : ∀ k, (coarseZ K.b f.1 k + ((K.R₀ * K.b : ℕ) : ℤ) + 1 - (coarseZ K.b f.1 k - ((K.R₀ * K.b : ℕ) : ℤ))).toNat =
      2 * (K.R₀ * K.b) + 1 := fun k => by omega
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The constant of the bound of a single term. -/
def cG (K : Construction N ε) (r : ℝ) (d : ℕ) : ℝ :=
  Real.exp (|r| * ((2 * (K.R₀ * K.b) : ℕ) : ℝ)) * boundM (N := N) K d

/-- The bound of the norm of the part of `g_f`. -/
def boundG (K : Construction N ε) (r : ℝ) (d : ℕ) : ℝ≥0∞ :=
  (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * (((2 * K.R₀ + 3) ^ 4 * 4 : ℕ) *
    (((2 * (K.R₀ * K.b) + 1) ^ 4 * 4 + 1 : ℕ) ^ d * ENNReal.ofReal (cG K r d)))

theorem boundG_ne_top (K : Construction N ε) (r : ℝ) (d : ℕ) : boundG (N := N) K r d ≠ ⊤ := by
  unfold boundG
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) ENNReal.ofReal_ne_top))

theorem kernANorm_gZ (K : Construction N ε) (r : ℝ) (d : ℕ) :
    YMFlow.M2.kernANorm (YMFlow.M2.posZ K.b) r (fun s : Fin d → MSlot (FineZ K.b) (Link ℤ) N =>
      ∑' f : Link ℤ, taylorKernel (gZ K f) d s) ≤ boundG K r d := by
  classical
  unfold YMFlow.M2.kernANorm
  refine iSup₂_le fun x i => ?_
  let G : (Fin d → FineZ K.b ⊕ Link ℤ) → Link ℤ → ℝ≥0∞ := fun e f =>
    if f ∈ cand K x ∧ e ∈ Fintype.piFinset (fun _ : Fin d => nearZ K f) then ENNReal.ofReal (cG K r d) else 0
  have hterm : ∀ (es : {es : Fin d → FineZ K.b ⊕ Link ℤ // es i = x}) (α : Fin d → LieIdx N) (f : Link ℤ),
      ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam (YMFlow.M2.posZ K.b) es.1)) *
        ‖taylorKernel (gZ K f) d (fun k => (es.1 k, α k))‖ₑ ≤ G es.1 f := by
    intro es α f
    by_cases hT : taylorKernel (gZ K f) d (fun k => (es.1 k, α k)) = 0
    · rw [hT, enorm_zero, mul_zero]; exact zero_le
    have hdep : ∀ k, es.1 k ∈ YMFlow.Lib.Taylor.depZ K f := fun k => dep_of_ne K f _ hT k
    have hcand : f ∈ cand K x := es.2 ▸ mem_cand K f _ (hdep i)
    have hnear : es.1 ∈ Fintype.piFinset (fun _ : Fin d => nearZ K f) :=
      Fintype.mem_piFinset.2 fun k => mem_nearZ_of_depZ K f _ (hdep k)
    simp only [G]
    rw [if_pos ⟨hcand, hnear⟩, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (Real.exp_le_exp.2 ?_) (abs_taylorKernel_gZ_le K f _)
      (abs_nonneg _) (Real.exp_pos _).le)
    have hD : (YMFlow.M2.posDiam (YMFlow.M2.posZ K.b) es.1 : ℝ) ≤ ((2 * (K.R₀ * K.b) : ℕ) : ℝ) := by
      exact_mod_cast YMFlow.Lib.LatticeSym.posDiam_le K f es.1 hdep
    exact (mul_le_mul_of_nonneg_right (le_abs_self r) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hD (abs_nonneg r))
  have hsumG : ∀ f : Link ℤ, ∑' e, G e f ≤
      if f ∈ cand K x then (((2 * (K.R₀ * K.b) + 1) ^ 4 * 4 + 1 : ℕ) : ℝ≥0∞) ^ d * ENNReal.ofReal (cG K r d)
      else 0 := by
    intro f
    rw [tsum_eq_sum (s := Fintype.piFinset (fun _ : Fin d => nearZ K f)) fun e he => by
      simp only [G]; rw [if_neg fun h => he h.2]]
    split_ifs with hf
    · calc ∑ e ∈ Fintype.piFinset (fun _ : Fin d => nearZ K f), G e f
            ≤ ∑ _e ∈ Fintype.piFinset (fun _ : Fin d => nearZ K f), ENNReal.ofReal (cG K r d) :=
              Finset.sum_le_sum fun e _ => by simp only [G]; split_ifs <;> simp
        _ = ((Fintype.piFinset (fun _ : Fin d => nearZ K f)).card : ℝ≥0∞) * ENNReal.ofReal (cG K r d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by
              gcongr
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              push_cast
              gcongr
              exact_mod_cast card_nearZ_le K f
    · exact le_of_eq (Finset.sum_eq_zero fun e _ => by simp only [G]; rw [if_neg fun h => hf h.1])
  calc _ ≤ ∑' es : {es : Fin d → FineZ K.b ⊕ Link ℤ // es i = x}, ∑ _α : Fin d → LieIdx N,
          ∑' f : Link ℤ, G es.1 f := by
        refine ENNReal.tsum_le_tsum fun es => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun α _ => ?_
        calc _ ≤ ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam (YMFlow.M2.posZ K.b) es.1)) *
              ∑' f, ‖taylorKernel (gZ K f) d (fun k => (es.1 k, α k))‖ₑ := by
              gcongr
              exact enorm_tsum_le_tsum_enorm
          _ = ∑' f, ENNReal.ofReal (Real.exp (r * YMFlow.M2.posDiam (YMFlow.M2.posZ K.b) es.1)) *
              ‖taylorKernel (gZ K f) d (fun k => (es.1 k, α k))‖ₑ := ENNReal.tsum_mul_left.symm
          _ ≤ _ := ENNReal.tsum_le_tsum fun f => hterm es α f
    _ = (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d *
          ∑' f : Link ℤ, ∑' es : {es : Fin d → FineZ K.b ⊕ Link ℤ // es i = x}, G es.1 f := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        push_cast
        rfl
    _ ≤ (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * ∑' f : Link ℤ, ∑' e, G e f := by
        gcongr with f
        exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun e => G e f)
    _ ≤ (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * ∑' f : Link ℤ,
          (if f ∈ cand K x then (((2 * (K.R₀ * K.b) + 1) ^ 4 * 4 + 1 : ℕ) : ℝ≥0∞) ^ d *
            ENNReal.ofReal (cG K r d) else 0) := by
        gcongr with f
        exact hsumG f
    _ ≤ _ := by
        unfold boundG
        gcongr
        rw [tsum_eq_sum (s := cand K x) fun f hf => if_neg hf, Finset.sum_ite_mem, Finset.inter_self,
          Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_cand_le K x

theorem kernANorm_seedZ (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l)
    (r : ℝ) (j d : ℕ) (hd : 1 ≤ d) :
    YMFlow.M2.kernANorm (YMFlow.M2.posZ K.b) r (seedZ K H q G j d) ≤
      (boundG K r d + ((∑ α : Fin d → LieIdx N, ‖luK (logUpsilonNeg H) d α‖₊ : ℝ≥0) : ℝ≥0∞)) +
        (Fintype.card (LieIdx N) : ℝ≥0∞) ^ d * (G ((j + 2 - d) / 2) d).wnorm r := by
  show YMFlow.M2.kernANorm (YMFlow.M2.posZ K.b) r (fun s =>
    ((if d = j + 2 then ∑' f : Link ℤ, taylorKernel (gZ K f) d s else 0) +
    (if d = j then ∑' x : FineZ K.b, taylorKernel (fun X : FineZ K.b ⊕ Link ℤ → Lie N =>
      logUpsilonNeg H (X (Sum.inl x))) d s else 0)) +
    (if 2 ≤ d ∧ d ≤ j + 2 ∧ (j + 2 - d) % 2 = 0 ∧ (j + 2 - d) / 2 ≤ q then
      (d.factorial : ℝ)⁻¹ * fineSlots (Co := Link ℤ) ((G ((j + 2 - d) / 2) d).fineCoordZ K.b) s else 0)) ≤ _
  refine (YMFlow.Lib.Taylor.kernANorm_add_le _ r _ _).trans (add_le_add ((YMFlow.Lib.Taylor.kernANorm_add_le _ r _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (YMFlow.Lib.Resolvent.kernANorm_ite _ r _ _).trans (kernANorm_gZ K r d)
  · exact (YMFlow.Lib.Resolvent.kernANorm_ite _ r _ _).trans (kernANorm_lu (YMFlow.M2.posZ K.b) r (logUpsilonNeg H) hd)
  · exact (YMFlow.Lib.Resolvent.kernANorm_ite _ r _ _).trans (YMFlow.Lib.Resolvent.kernANorm_form K.b r (G ((j + 2 - d) / 2) d))

theorem partNorm (K : Construction N ε) : M2.Vertices.PartNorm K := by
  intro r j d _
  by_cases hH : Nonempty (HaarChart N)
  · obtain ⟨H0⟩ := hH
    refine ⟨(boundG K r d).toReal + ((∑ α : Fin d → LieIdx N, ‖luK (logUpsilonNeg H0) d α‖₊ : ℝ≥0) : ℝ),
      fun H q G => ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [kernANorm_zero_deg]; exact zero_le
    · refine (kernANorm_seedZ K H q G r j d hd).trans (le_of_eq ?_)
      congr 1
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg _), ENNReal.ofReal_toReal (boundG_ne_top K r d),
        ENNReal.ofReal_coe_nnreal]
      simp only [luK_eq H H0]
  · exact ⟨0, fun H => absurd ⟨H⟩ hH⟩

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open Finset Metric
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem bound_onTorus {c' : ℝ} {Cj' : ℕ → ℝ} (W : LocalTerms N c' Cj') (L : ℕ+) {rF ρ : ℝ}
    (hW : ∀ A : Field (Torus L) (Lie N), ‖A‖ < rF → ContinuousAt (fun A => W.onTorus (expField A)) A)
    (hρ : ρ < rF) : ∃ M : ℝ, 0 ≤ M ∧ ∀ A : Field (Torus L) (Lie N), ‖A‖ ≤ ρ →
      |W.onTorus (expField A)| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Field (Torus L) (Lie N)) ρ).exists_bound_of_continuousOn
    (f := fun A => W.onTorus (expField A)) fun A hA =>
      (hW A (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hA) hρ)).continuousWithinAt
  refine ⟨max M 0, le_max_right _ _, fun A hA => ?_⟩
  have := hM A (mem_closedBall_zero_iff.2 hA)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus.TB

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem projLink_add (L : ℕ+) (e : Link ℤ) (v : Pt ℤ) : projLink L (e.1 + (L : ℤ) • v, e.2) = projLink L e := by
  refine Prod.ext (funext fun k => ?_) rfl
  simp [projLink, proj]

end YMFlow.Lib.Torus.TB
