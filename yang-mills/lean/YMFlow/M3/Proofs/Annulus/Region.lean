module

public import YMFlow.M3.Proofs.Annulus.BdT
public import YMFlow.M3.Proofs.Annulus.Contract
public import YMFlow.M3.Proofs.Annulus.TwoSum
public import YMFlow.M3.Proofs.Annulus.Zero
public import YMFlow.Lib.Poly.Poly03
public import YMFlow.Lib.Taylor.Taylor06

/-!
# l.annulus, helper: the region of the two vertices (B:976-984)

Points `p = (x, U, U')` of `ℝ⁴ × (ℝ⁴)³ × (ℝ⁴)³`: the separation of the centres and the offsets of the slots. The open
region `O_R = {R/9 < |x| < 9R, ‖U‖, ‖U'‖ < R/60}` contains the support of `η_R(x)θ_R(U,U')`; on it the displacements
`z_b = x + U_b - U'_b` of the lines satisfy `R/23 < |z_b| < 10R` (`legMap`). The atoms on `O_R`: the phases
`φ_b = phase(x, U_b, U'_b)` (homogeneous of degree two) and the cutoffs.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

/-- The points `(x, U, U')`. -/
abbrev Sp3 : Type := Sp (Fin 3 → Dir → ℝ) (Fin 3 → Dir → ℝ)

/-- The region of the two vertices. -/
def ORg (R : ℝ) : Set Sp3 :=
  {p | R / 9 < enorm4 p.1 ∧ enorm4 p.1 < 9 * R ∧ ‖p.2.1‖ < R / 60 ∧ ‖p.2.2‖ < R / 60}

/-- The region of a line: the separation and the displacement. -/
def OL (R : ℝ) : Set ((Dir → ℝ) × (Dir → ℝ)) :=
  {w | R / 9 < enorm4 w.1 ∧ enorm4 w.1 < 9 * R ∧ R / 23 < enorm4 w.2 ∧ enorm4 w.2 < 10 * R}

lemma isOpen_ORg (R : ℝ) : IsOpen (ORg R) := by
  have c := YMFlow.Lib.Misc.continuous_enorm4
  refine (isOpen_lt continuous_const (c.comp continuous_fst)).inter ((isOpen_lt (c.comp continuous_fst)
    continuous_const).inter ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const)))

lemma isOpen_OL (R : ℝ) : IsOpen (OL R) := by
  have c := YMFlow.Lib.Misc.continuous_enorm4
  refine (isOpen_lt continuous_const (c.comp continuous_fst)).inter ((isOpen_lt (c.comp continuous_fst)
    continuous_const).inter ((isOpen_lt continuous_const (c.comp continuous_snd)).inter
      (isOpen_lt (c.comp continuous_snd) continuous_const)))

/-- `p ↦ (x, x + U_b - U'_b)`. -/
def legMap (b : Fin 3) : Sp3 →L[ℝ] (Dir → ℝ) × (Dir → ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _ +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Dir → ℝ) b).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Dir → ℝ) b).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

lemma legMap_apply (b : Fin 3) (p : Sp3) : legMap b p = (p.1, p.1 + p.2.1 b - p.2.2 b) := rfl

lemma norm_legMap (b : Fin 3) : ‖legMap b‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => ?_
  rw [legMap_apply, Prod.norm_def]
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2.1 b‖ ≤ ‖p‖ := (norm_le_pi_norm p.2.1 b).trans ((norm_fst_le p.2).trans (norm_snd_le p))
  have h3 : ‖p.2.2 b‖ ≤ ‖p‖ := (norm_le_pi_norm p.2.2 b).trans ((norm_snd_le p.2).trans (norm_snd_le p))
  have h4 : ‖p.1 + p.2.1 b - p.2.2 b‖ ≤ ‖p.1‖ + ‖p.2.1 b‖ + ‖p.2.2 b‖ :=
    (norm_sub_le _ _).trans (by linarith [norm_add_le p.1 (p.2.1 b)])
  refine max_le (by linarith [norm_nonneg p]) (by linarith)

lemma enorm4_sub_le (x y : Dir → ℝ) : enorm4 (x - y) ≤ enorm4 x + enorm4 y := by
  rw [sub_eq_add_neg]
  exact (YMFlow.Lib.Taylor.enorm4_add_le x (-y)).trans (by rw [YMFlow.Lib.Taylor.enorm4_neg])

lemma legMap_mem {R : ℝ} (hR : 0 < R) {p : Sp3} (hp : p ∈ ORg R) (b : Fin 3) : legMap b p ∈ OL R := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  rw [legMap_apply]
  have u1 : enorm4 (p.2.1 b) ≤ 2 * (R / 60) :=
    (YMFlow.Lib.Poly.enorm4_le _).trans (by linarith [norm_le_pi_norm p.2.1 b])
  have u2 : enorm4 (p.2.2 b) ≤ 2 * (R / 60) :=
    (YMFlow.Lib.Poly.enorm4_le _).trans (by linarith [norm_le_pi_norm p.2.2 b])
  have d : enorm4 (p.2.1 b - p.2.2 b) ≤ R / 15 := (enorm4_sub_le _ _).trans (by linarith)
  have e1 : enorm4 (p.1 + p.2.1 b - p.2.2 b) ≤ enorm4 p.1 + R / 15 := by
    rw [add_sub_assoc]; exact (YMFlow.Lib.Taylor.enorm4_add_le _ _).trans (by linarith)
  have e2 : enorm4 p.1 ≤ enorm4 (p.1 + p.2.1 b - p.2.2 b) + R / 15 := by
    have := enorm4_sub_le (p.1 + p.2.1 b - p.2.2 b) (p.2.1 b - p.2.2 b)
    rw [show p.1 + p.2.1 b - p.2.2 b - (p.2.1 b - p.2.2 b) = p.1 by abel] at this
    linarith
  exact ⟨h1, h2, by linarith, by linarith⟩

lemma norm_lt_of_ORg {R : ℝ} (hR : 0 < R) {p : Sp3} (hp : p ∈ ORg R) : ‖p‖ < 9 * R := by
  obtain ⟨_, h2, h3, h4⟩ := hp
  have h1 : ‖p.1‖ < 9 * R := (YMFlow.Lib.Poly.norm_le_enorm4 _).trans_lt h2
  rw [Prod.norm_def, Prod.norm_def]
  exact max_lt h1 (max_lt (by linarith) (by linarith))

/-! ## The phases -/

/-- The phase of the transports of the slot `b` (`Contract.phase`). -/
def phaseF (b : Fin 3) (p : Sp3) : ℝ := phase p.1 (p.2.1 b) (p.2.2 b)

lemma cd_phaseF (b : Fin 3) : ContDiff ℝ ∞ (phaseF b) := by
  unfold phaseF phase LineFrame.dot4 perpV Matrix.mulVec dotProduct
  fun_prop

lemma phase_smul (c : ℝ) (x u u' : Dir → ℝ) : phase (c • x) (c • u) (c • u') = c ^ 2 * phase x u u' := by
  have k : ∀ f g : Dir → ℝ, ∑ i, (c • f) i * (c • g) i = c ^ 2 * ∑ i, f i * g i := fun f g => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  unfold phase LineFrame.dot4
  rw [← smul_add, perpV_smul, perpV_smul, k, k]
  ring

lemma phaseF_smul (b : Fin 3) (c : ℝ) (p : Sp3) : phaseF b (c • p) = c ^ 2 * phaseF b p :=
  phase_smul c _ _ _

lemma cd3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ 3 f :=
  h.of_le (WithTop.coe_le_coe.2 le_top)

lemma bdR_phaseF (b : Fin 3) : BdR ORg 2 0 (fun _ => phaseF b) := by
  have := BdR.homog (O := ORg) (cd3 (cd_phaseF b)) 2 (phaseF_smul b) (ρ := 9)
    (fun R _ => isOpen_ORg R) (fun R hR p hp => norm_lt_of_ORg (by linarith) hp)
  exact this

end YMFlow.M3.Proofs.Annulus
