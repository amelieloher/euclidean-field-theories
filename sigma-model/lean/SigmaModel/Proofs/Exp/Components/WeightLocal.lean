module

public import SigmaModel.Proofs.Exp.Components.MarkedLocal
public import SigmaModel.Proofs.Exp.Components.OptionalLocal

/-! WeightLocal, dependence of the selection integral on its output support (L1471, L1501–L1505). -/

public section

namespace SigmaModel

open Bg.Polymer ExpMarginals ExpRegion ExpComponents MeasureTheory Classical

namespace ExpComponents

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {C : Finset (StepLabel G G')}
    {V W : Config G' n} (h : OutputContext X C V W)

local notation "B" => supportUnion X.supp C
local notation "m" => StepOn.patternOf C

include h

theorem OutputContext.good_iff : X.GoodOutput C V ↔ X.GoodOutput C W := by
  constructor <;> intro hv l hl f hf hm
  all_goals
    have hd := h.diff_eq (coarse_edges_mono X
      (Finset.subset_biUnion_of_mem X.supp hl) hf)
    first | rw [← hd]; exact hv l hl f hf hm | rw [hd]; exact hv l hl f hf hm

theorem OutputContext.integrand_eq (A : G' → Option Lattice) (q : Config G n) :
    X.integrand B C V A q = X.integrand B C W A q := by
  classical
  unfold StepOn.integrand
  dsimp only
  rw [h.marked_eq q]
  congr 1
  exact Finset.prod_congr rfl fun l hl => h.factor_eq q hl

theorem OutputContext.weight_eq {d : ℕ} {δ κ : ℝ}
    (hF : X.F.IsRegular X.T d X.M X.u 32 δ) (hK : X.K.IsRegular X.T X.M X.u 32 κ) :
    X.selections.weight C V = X.selections.weight C W := by
  classical
  unfold StepOn.selections
  dsimp only
  unfold StepOn.weightIn
  by_cases hg : X.GoodOutput C V
  · rw [ite_eq_left hg,ite_eq_left (h.good_iff.mp hg)]
    apply Finset.sum_congr rfl
    intro σ _
    apply integral_congr_ae
    filter_upwards [] with η
    apply integral_congr_ae
    filter_upwards [] with Z
    let A := X.choice B m σ
    have hA (Y : G') (k : Lattice) (hk : A Y = some k) : k ∈ X.g.block := by
      unfold A StepOn.choice at hk
      split at hk
      · rename_i hy
        cases he : σ ⟨Y,hy⟩ with
        | none => simp [he] at hk
        | some i =>
          simp [he] at hk
          exact hk ▸ i.property
      · simp at hk
    rw [h.integrand_eq A]
    let q := X.sample B m V η Z
    let q' := X.sample B m W η Z
    have hctx : ReadContext X B C W q q' :=
      ⟨h.scales.grid,h.coarse,h.scales.side,Finset.Subset.rfl,h.scales.avg,
        fun x hx => IntegralBase.sample_on_region X h.scales.grid h.coarse B m W V h.agree
          η Z x (sites_mono X (read_subset_support X h.scales.grid h.scales.side C) hx)⟩
    exact hctx.integrand_eq A hA hF hK h.scales.threshold h.scales.radius h.scales.mask
  · rw [ite_eq_right hg,ite_eq_right (mt h.good_iff.mpr hg)]

end ExpComponents

namespace ExpComponents

private theorem local_scales_uniform (hLarge : LargeStep.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForDiskSteps n Cl fun _ _ _ _ _ X =>
      0 < X.u' ∧ (X.g.side : ℝ) * (X.S.rStar * Real.log (2 / X.u')) ≤ X.M / 8 := by
  obtain ⟨P₀,hLarge⟩ := hLarge n 0 Cl hn
  refine ⟨0,2,P₀,fun L hL σ a => ⟨1,le_rfl,fun W hW =>
    ⟨1,le_rfl,fun Kc hKc => ⟨1,le_rfl,fun P hP => ?_⟩⟩⟩⟩
  let J : ℝ := max 1 (40 * (L : ℝ) * Cl.R)
  obtain ⟨H₀,hLarge⟩ := hLarge P hP L hL J (le_max_left _ _)
  refine ⟨H₀,?_⟩
  intro H hH k hk X₀ hX 𝕜 _ G G' _ _ X r δ κ he hR
  subst X₀
  have hs := hLarge H hH σ a W Kc k hk X.toStepData hX
  obtain ⟨ε,κ₀,C₀,hS,hKer,_⟩ := hX.kernels
  have hside : (X.g.side : ℝ) ≤ 5 * L := by
    rcases hX.side with he | he
    · rw [he]
      linarith [Nat.cast_nonneg (α := ℝ) L]
    · rw [he]
      push_cast
      rfl
  have hRad : X.S.rStar = Cl.R := by rw [hS]; rfl
  have hRp : 0 < Cl.R := by
    have h₂ : 0 < 2 * √(2 : ℝ) := by positivity
    exact pos_of_mul_pos_right (h₂.trans_le hCl.radius) hCl.c_pos.le
  have hJ : 8 * (X.g.side : ℝ) * Cl.R ≤ J := by
    have hp := mul_le_mul_of_nonneg_right hside hRp.le
    linarith [le_max_right 1 (40 * (L : ℝ) * Cl.R)]
  have hu' : 0 < X.u' := hs.ratioU.1.trans_le hs.ratioU.2.1
  have hlog : Real.log (2 / X.u') ≤ Real.log (2 / X.u) := by
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hs.ratioU.1 hs.ratioU.2.1
  refine ⟨hu',?_⟩
  rw [hRad]
  by_cases hsign : 0 ≤ Real.log (2 / X.u')
  · have hle := (mul_le_mul_of_nonneg_right hJ hsign).trans
        ((mul_le_mul_of_nonneg_left hlog
          ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))).trans hs.mask)
    linarith [show 8 * (X.g.side : ℝ) * (Cl.R * Real.log (2 / X.u')) =
        (8 * (X.g.side : ℝ) * Cl.R) * Real.log (2 / X.u') by ring]
  · have hneg := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) X.g.side)
        (mul_nonpos_of_nonneg_of_nonpos hRp.le (le_of_not_ge hsign))
    linarith [Nat.cast_nonneg (α := ℝ) X.M]

private theorem trivial_mono {n : ℕ}
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn 𝕜 n G G' → Prop) :
    IsMonotoneForDiskSteps n (fun _ _ _ _ _ X => Q X) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
  exact h

end ExpComponents

theorem WeightLocal.proof_of (hLarge : LargeStep.Stmt) : WeightLocal.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have hs := readScales_uniform hLarge n Cl hn hCl
  have ho := local_scales_uniform hLarge n Cl hn hCl
  refine (hs.and hn₂ ho (ExpComponents.trivial_mono _) (ExpComponents.trivial_mono _)).mono
    hn₂ ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ he hR C hValid V W hw
  obtain ⟨hs,hu,hm⟩ := h 𝕜 G G' X r δ κ he hR
  exact (show OutputContext X C V W from ⟨hs,hR.coarse,hu,hm,hw⟩).weight_eq
    hR.smooth hR.cover

end SigmaModel

