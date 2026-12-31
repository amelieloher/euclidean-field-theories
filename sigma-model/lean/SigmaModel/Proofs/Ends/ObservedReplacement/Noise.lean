module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Rule

/-!
# The support of the rule of `CompactObservedReplacement` (P2:L1712–1724, L1750–1753)

On the support both fine means of a touched block are at least `5/8` and the observation rotation
carries the old unit mean close to the new one. So the rule keeps every noise chord, and the pair of
fine fields lies in the closure of the set where the weight is positive.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.CompactObservedReplacement

noncomputable section

variable {g : Grid} {φ : ℝ → ℝ} {y : g.X} {r D : ℕ}

/-- The density is positive only where the weight and all observation weights are. -/
theorem pos_of_failFn_pos {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : ∀ z, 0 ≤ w z)
    {z : (Config g.X 3 × Config g.Y 3) × Mark g y r} (h : 0 < failFn φ w z) :
    0 < w (joinState (z.1.1, fineRot (extA z.2) z.1.1)) ∧
      ∀ Y : obsSet g y r, 0 < phi (g.mean φ z.1.1 Y.val)
        (g.mean φ (fineRot (extA z.2) z.1.1) Y.val) (z.2.2 Y) := by
  have hp : 0 ≤ ∏ Y : obsSet g y r,
      obsWeightAt φ z.1.1 (fineRot (extA z.2) z.1.1) Y.val (z.2.2 Y) :=
    Finset.prod_nonneg fun _ _ => phi_nonneg _ _ _
  have h1 := pos_of_mul_pos_left h hp
  have h2 := pos_of_mul_pos_right h (hw _)
  refine ⟨h1, fun Y => lt_of_le_of_ne (phi_nonneg _ _ _) fun h3 => h2.ne' ?_⟩
  exact Finset.prod_eq_zero (Finset.mem_univ Y) h3.symm

/-- The pair of fine fields of the support of the rule. -/
theorem join_mem_closure {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : ∀ z, 0 ≤ w z)
    {z : (Config g.X 3 × Config g.Y 3) × Mark g y r}
    (h : z ∈ closure {z : (Config g.X 3 × Config g.Y 3) × Mark g y r | 0 < failFn φ w z}) :
    (joinState (z.1.1, fineRot (extA z.2) z.1.1) : Config (g.X ⊕ g.X) 3) ∈
      closure {z | 0 < w z} :=
  map_mem_closure (f := fun z : (Config g.X 3 × Config g.Y 3) × Mark g y r =>
    (joinState (z.1.1, fineRot (extA z.2) z.1.1) : Config (g.X ⊕ g.X) 3))
    continuous_join h fun _ hz => (pos_of_failFn_pos hw hz).1

/-- Closed bounds on one touched block: two long means, and close transported unit means. -/
def GoodBlock (m m' : E) (h : G) : Prop :=
  5 / 8 ≤ ‖m‖ ∧ 5 / 8 ≤ ‖m'‖ ∧ ‖‖m'‖ • op h m - ‖m‖ • m'‖ ≤ 1 / 4 * ‖m‖ * ‖m'‖

theorem isClosed_goodBlock {Z : Type*} [TopologicalSpace Z] {m m' : Z → E} {h : Z → G}
    (hm : Continuous m) (hm' : Continuous m') (hh : Continuous h) :
    IsClosed {z | GoodBlock (m z) (m' z) (h z)} := by
  have h1 : Continuous fun z => op (h z) (m z) := (continuous_op.comp hh).clm_apply hm
  exact (isClosed_le continuous_const hm.norm).inter
    ((isClosed_le continuous_const hm'.norm).inter
      (isClosed_le ((hm'.norm.smul h1).sub (hm.norm.smul hm')).norm
        ((continuous_const.mul hm.norm).mul hm'.norm)))

theorem smul_sub_eq_smul_hat {m m' : E} (hm : m ≠ 0) (hm' : m' ≠ 0) (h : G) :
    ‖m'‖ • op h m - ‖m‖ • m' = (‖m‖ * ‖m'‖) • (op h (hat m) - hat m') := by
  have h1 : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have h2 : ‖m'‖ ≠ 0 := norm_ne_zero_iff.mpr hm'
  unfold hat
  rw [map_smul, smul_sub, smul_smul, smul_smul]
  congr 2
  · field_simp
  · field_simp

theorem goodBlock_of_phi_pos {m m' : E} {h : G} (hp : 0 < phi m m' h) : GoodBlock m m' h := by
  obtain ⟨h1, h2, h3⟩ := of_phi_pos hp
  have hm : m ≠ 0 := norm_pos_iff.mp (by linarith)
  have hm' : m' ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨h1.le, h2.le, ?_⟩
  rw [smul_sub_eq_smul_hat hm hm', norm_smul, Real.norm_of_nonneg (by positivity),
    show 1 / 4 * ‖m‖ * ‖m'‖ = ‖m‖ * ‖m'‖ * (1 / 4) by ring]
  exact mul_le_mul_of_nonneg_left h3.le (by positivity)

theorem GoodBlock.norm_hat_sub {m m' : E} {h : G} (hg : GoodBlock m m' h) :
    ‖op h (hat m) - hat m'‖ ≤ 1 / 4 := by
  obtain ⟨h1, h2, h3⟩ := hg
  have hm : m ≠ 0 := norm_pos_iff.mp (by linarith)
  have hm' : m' ≠ 0 := norm_pos_iff.mp (by linarith)
  have h4 : 0 < ‖m‖ * ‖m'‖ := mul_pos (norm_pos_iff.mpr hm) (norm_pos_iff.mpr hm')
  rw [smul_sub_eq_smul_hat hm hm', norm_smul, Real.norm_of_nonneg h4.le,
    show 1 / 4 * ‖m‖ * ‖m'‖ = ‖m‖ * ‖m'‖ * (1 / 4) by ring] at h3
  exact le_of_mul_le_mul_left h3 h4

/-- The bounds of the touched blocks hold on the support. -/
theorem goodBlock_of_mem_closure {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : ∀ z, 0 ≤ w z)
    {z : (Config g.X 3 × Config g.Y 3) × Mark g y r}
    (h : z ∈ closure {z : (Config g.X 3 × Config g.Y 3) × Mark g y r | 0 < failFn φ w z})
    (Y : obsSet g y r) :
    GoodBlock (g.mean φ z.1.1 Y.val) (g.mean φ (fineRot (extA z.2) z.1.1) Y.val) (z.2.2 Y) := by
  have hc : IsClosed {z : (Config g.X 3 × Config g.Y 3) × Mark g y r |
      GoodBlock (g.mean φ z.1.1 Y.val) (g.mean φ (fineRot (extA z.2) z.1.1) Y.val)
        (z.2.2 Y)} :=
    isClosed_goodBlock
      (Continuous.comp (g := fun q : Config g.X 3 => g.mean φ q Y.val)
        (f := fun z : (Config g.X 3 × Config g.Y 3) × Mark g y r => z.1.1)
        (continuous_mean φ Y.val) (continuous_fst.comp continuous_fst))
      (Continuous.comp (g := fun q : Config g.X 3 => g.mean φ q Y.val)
        (f := fun z : (Config g.X 3 × Config g.Y 3) × Mark g y r => fineRot (extA z.2) z.1.1)
        (continuous_mean φ Y.val) continuous_fine_mark)
      ((continuous_apply Y).comp (continuous_snd.comp continuous_snd))
  exact closure_minimal (fun z hz => goodBlock_of_phi_pos ((pos_of_failFn_pos hw hz).2 Y)) hc h

/-- On the support the means stay long and every noise chord is kept. -/
theorem mean_and_chord_of_mem_closure {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : ∀ z, 0 ≤ w z)
    {s : Config g.X 3 × Config g.Y 3} {mark : Mark g y r}
    (h : (s, mark) ∈ closure {z : (Config g.X 3 × Config g.Y 3) × Mark g y r |
      0 < failFn φ w z}) (hm : ∀ Y, 3 / 4 < ‖g.mean φ s.1 Y‖) (Y : g.Y) :
    1 / 2 < ‖g.mean φ (jointRot φ (extA mark) (extB mark) s).1 Y‖ ∧
      g.noiseChord φ (jointRot φ (extA mark) (extB mark) s).1
        (jointRot φ (extA mark) (extB mark) s).2 Y = g.noiseChord φ s.1 s.2 Y := by
  change 1 / 2 < ‖g.mean φ (fineRot (extA mark) s.1) Y‖ ∧
    ‖(obsRot φ (extA mark) (extB mark) s.1 s.2 Y : E) -
      hat (g.mean φ (fineRot (extA mark) s.1) Y)‖ = ‖(s.2 Y : E) - hat (g.mean φ s.1 Y)‖
  by_cases hY : Y ∈ obsSet g y r
  · have hb : GoodBlock (g.mean φ s.1 Y) (g.mean φ (fineRot (extA mark) s.1) Y)
        (mark.2 ⟨Y, hY⟩) := goodBlock_of_mem_closure hw h ⟨Y, hY⟩
    have h1 := hb.1
    have h2 := hb.2.1
    refine ⟨by linarith, ?_⟩
    have h3 := hb.norm_hat_sub
    have h4 : hat (op (mark.2 ⟨Y, hY⟩) (g.mean φ s.1 Y))
        = op (mark.2 ⟨Y, hY⟩) (hat (g.mean φ s.1 Y)) := by
      unfold hat
      rw [map_smul, norm_op]
    have h5 := transport.map_hat (op (mark.2 ⟨Y, hY⟩) (g.mean φ s.1 Y))
      (g.mean φ (fineRot (extA mark) s.1) Y) (by rw [norm_op]; linarith) (by linarith)
      (by rw [h4]; exact h3)
    rw [obsRot_val, extB_in mark hY, ← h5, h4, ← map_sub, transport.norm_map, ← map_sub,
      norm_op]
  · have ha : ∀ x, g.index x = Y → extA mark x = 1 := fun x hx =>
      extA_of_not_mem mark (hx ▸ hY)
    have h1 : g.mean φ (fineRot (extA mark) s.1) Y = g.mean φ s.1 Y :=
      mean_block φ fun x hx => by rw [fineRot_apply, ha x hx, turnSpin_one]
    rw [h1, obsRot_eq_self φ ha (extB_out mark hY)]
    exact ⟨by linarith [hm Y], rfl⟩

/-- The noise clauses of the rule on short-chord charts (P2:L1714, L1724). -/
theorem rule_noise {w : Config (g.X ⊕ g.X) 3 → ℝ} (hw : ∀ z, 0 ≤ w z) {τ₀ : ℝ}
    (hτ : ∀ q : Config g.X 3, q ∈ chart τ₀ → ∀ Y, 3 / 4 < ‖g.mean φ q Y‖) (d : Tests)
    (hd : d.τ ≤ τ₀) (cnoise : ℝ) : g.NoiseMoves φ d (rule φ y r D w) cnoise false := by
  intro s mark hmem hchart r'
  have hm := hτ s.1 fun e => lt_of_lt_of_le (hchart e) hd
  have h := mean_and_chord_of_mem_closure (y := y) (r := r) (mark := mark) hw hmem hm
  refine ⟨fun Y => (h Y).1, fun hk => ?_, fun Y => (h Y).2.le, fun _ Y => (h Y).2,
    fun hp => ?_⟩
  · exact absurd hk (by change MoveKind.replacement ≠ MoveKind.noise; decide)
  · exact absurd hp Bool.false_ne_true

end

end SigmaModel.CompactObservedReplacement
