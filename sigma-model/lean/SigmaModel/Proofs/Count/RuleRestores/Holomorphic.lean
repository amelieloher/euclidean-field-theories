module

public import SigmaModel.Proofs.Count.RuleRestores.Over
public import SigmaModel.Statements.Step.DiskMajorants

/-! CountRuleHolomorphic (L7030–L7033).
-/

public section

open scoped ENNReal

namespace SigmaModel

open CountRuleRestore in
theorem CountRuleHolomorphic.proof_of (hD : RestoredDisk.Stmt) : CountRuleHolomorphic.Stmt := by
  intro n hn φ hφ Cl hCl
  obtain ⟨Cs, hCs, m, L₀, P₀, h⟩ := hD n Cl 0 hn hCl le_rfl
  refine ⟨L₀, 1, one_pos, ?_⟩
  intro L hL hL2 hev T V hT hV σ A C ρ hA hC hρ hρ' hco hdiff
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ C
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨max 3 K, max P₀ 1001, le_max_left _ _, lt_max_of_lt_right (by norm_num), ?_⟩
  intro C' hC' P Dlog hP _
  obtain ⟨H₁, h⟩ := h P ((le_max_left _ _).trans hP)
  have hP1 : 1000 < P := by linarith [(le_max_right P₀ 1001).trans hP]
  obtain ⟨H₂, hH₂, hO⟩ := countStepOver n L hn hL2 φ hφ P Dlog hP1
  refine ⟨max H₁ H₂, lt_max_of_lt_right hH₂, ?_⟩
  intro H hH e v hf j hj G G' _ _ _ _ U U' w w' hc hl hl' hww hm hm' i hi s b hb F hF a d t R R'
    hR hR' ha
  have hsc := hO H ((le_max_right _ _).trans hH) i j hi hj
  have hFr : F.formal.sym = turnCodes ∧ F.formal.grid i = ordinaryGrid φ L ∧
      F.formal.IsRegular Cl F.form (fun i => (F.formal.ops i).cov) F.root ∧
      CoefBound (F.formal.poly i) σ C := by
    rcases hF with rfl | rfl
    · refine ⟨hT.2.2.1, ?_, hT.2.2.2, (hco i).1⟩
      rw [hT.2.1]; cases i with
      | zero => omega
      | succ i => rfl
    · refine ⟨hV.2.2.1, ?_, hV.2.2.2, (hco i).2⟩
      rw [hV.2.1]; cases i with
      | zero => omega
      | succ i => rfl
  obtain ⟨hsym, hgrid, hreg, hcoef⟩ := hFr
  let X := F.stepData Cl s i b W Kc
  have hXr : X.IsRegular Cl n L σ C W Kc P H j := by
    have := hreg.isRegular_stepData (s := s) (W := W) (Kc := Kc) (i := i) (b := b)
      (by rw [hgrid]; exact .inl rfl) hcoef hb
    rwa [show s.N - i = j by change i + j - i = j; omega] at this
  have hKw : K * s.M (i + 1) ≤ w' := by
    refine le_trans ?_ hm'
    have : s.M (i + 1) = stepM n L H (j - 1) := by
      change stepM n L H (i + j - (i + 1)) = _
      congr 1; omega
    rw [this]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC') (Nat.cast_nonneg _)
  have hover : ∀ z ∈ Metric.ball t R', (X.onTorus U U' (a.line d z).smooth
      (a.line d z).cover).IsOver X (a.line d z).bulk 7 K (2 * 4 * s.δ i) (2 * 4 * s.ω i) w' true :=
    fun z hz => hsc.2.2 b hb X rfl hgrid hsym rfl rfl rfl rfl G G' U U' w w' K hc hl' hww hKw 7 32 4
      (.inl rfl) le_rfl (by norm_num) le_rfl _ (ha z hz)
  have eD : ∀ z : ℂ, (⟨a.bulk.vol + z * d.bulk.vol, a.bulk.smooth + z • d.bulk.smooth,
      a.bulk.cover + z • d.bulk.cover⟩ : BulkPart ℂ n) = (a.line d z).bulk := fun z => by
    simp [CountRemainder.bulk, CountRemainder.line]
  have eF : ∀ z : ℂ, a.smooth + z • d.smooth = (a.line d z).smooth := fun z => by
    simp only [CountRemainder.smooth, CountRemainder.line, smul_add]; abel
  have eK : ∀ z : ℂ, a.cover + z • d.cover = (a.line d z).cover := fun z => by
    simp only [CountRemainder.cover, CountRemainder.line, smul_add]; abel
  have key := h H ((le_max_left _ _).trans hH) j hj X hXr G G' U U' a.bulk d.bulk a.smooth d.smooth
    a.cover d.cover 7 (2 * 4 * s.δ i) (2 * 4 * s.ω i) w' _ _ t R R' hR hR'
    (fun z hz => by simpa only [eD, eF, eK] using hover z hz) le_rfl le_rfl e v hf
  simp only [eD, eF, eK] at key
  obtain ⟨-, -, kbs, kbc, ksplit, kall⟩ := key
  have hcl : Metric.closedBall t R ⊆ Metric.ball t R' := Metric.closedBall_subset_ball hR'
  have zero : DiffContOnCl ℂ (fun _ : ℂ => (0 : ℂ)) (Metric.ball t R) := diffContOnCl_const
  refine ⟨fun ch o P E q hq m hm B => ?_, fun o P E q hq m hm B =>
    (kbs o P E q hq m hm B).diffContOnCl_ball hcl, fun P J q => ⟨?_, ?_⟩, fun P J q =>
    (kbc P J q).diffContOnCl_ball hcl⟩
  · cases ch with
    | true =>
      have h0 : (fun _ : ℂ => iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => (0 : ℂ)) 0
          (fun j => Pi.single j 1)) = fun _ => 0 := by
        funext z
        rw [show (fun _ : Fin m → ℝ => (0 : ℂ)) = 0 from rfl, iteratedFDeriv_zero]
        rfl
      change DiffContOnCl ℂ (fun _ : ℂ => iteratedFDeriv ℝ m (fun _ : Fin m → ℝ => (0 : ℂ)) 0
          (fun j => Pi.single j 1)) _
      rw [h0]
      exact zero
    | false =>
      refine DifferentiableOn.diffContOnCl_ball (U := Metric.ball t R') ?_ hcl
      refine (((ksplit true).1 o P E q hq m hm B).add
        ((ksplit false).1 o P E q hq m hm B)).congr fun z hz => ?_
      obtain ⟨-, -, -, hreg', -⟩ := kall z hz
      exact splitRestoredTerms_jet U' w' (by exact_mod_cast hm) (fun small => (hreg' small).1) hq B
  · exact zero
  · refine DifferentiableOn.diffContOnCl_ball (U := Metric.ball t R') ?_ hcl
    refine (((ksplit true).2 P J q).add ((ksplit false).2 P J q)).congr fun z _ => ?_
    exact (congrFun (congrFun (congrFun (splitRestoredCover_add U' w' _) P) J) q).symm

end SigmaModel
