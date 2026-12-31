module

public import YMFlow.M1.Proofs.ManySteps.SemiAbs
public import YMFlow.M1.Statements.Covariance
import YMFlow.Lib.Misc.Misc09

/-!
# The semigroup law for a realization of `Z_{m', i+i'}`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

theorem act_sum_fin {K : Kern} {q : ℕ} {R CB : ℝ} (hK : RowQ K q R) {ι : Type} (S : Finset ι)
    {B : ι → Field ℤ (Lie N)} (hCB : 0 ≤ CB)
    (hB : ∀ s e, ‖B s e‖ ≤ CB * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    K.act (fun e => ∑ s ∈ S, B s e) = fun e => ∑ s ∈ S, K.act (B s) e := by
  funext e
  simp only [Kern.act, Finset.smul_sum]
  exact Summable.tsum_finsetSum fun s _ => Summable.of_norm (act_bound hK (B s) hCB (hB s) e).1

omit [MeasurableSpace Ω₀] in
/-- `Z_{m',i+i'} = Z_{m',i} + J_{m',i} Z_{m'+i,i'}`. -/
theorem zsum_split {p : BlockParams} {c C : ℝ} (hJ : JHyp p c C) (m' i i' : ℕ)
    {Z : Fin (i + i') → Ω₀ → Field ℤ (Lie N)} {ω : Ω₀}
    (hω : ∀ s : Fin i', GrowsPoly (Z (Fin.natAdd i s) ω)) :
    _root_.YMFlow.Covariance.Zsum p m' Z ω =
      _root_.YMFlow.Covariance.Zsum p m' (fun t => Z (Fin.castAdd i' t)) ω +
        (Jmulti p m' i).act
          (_root_.YMFlow.Covariance.Zsum p (m' + i) (fun s => Z (Fin.natAdd i s)) ω) := by
  classical
  -- the common bound for the fields `J_{m'+i,s} Z_{i+s}`
  have hg : ∀ s : Fin i', GrowsPoly ((Jmulti p (m' + i) s).act (Z (Fin.natAdd i s) ω)) := by
    intro s
    obtain ⟨CB, q, hBb⟩ := hω s
    obtain ⟨R, hR⟩ := jrowQ hJ (m' + i) s q
    exact GrowsPoly_act hR (GrowsPoly.const_nonneg hBb) hBb
  obtain ⟨CB, q, hCB, hb⟩ := growsPoly_uniform
    (fun s : Fin i' => (Jmulti p (m' + i) s).act (Z (Fin.natAdd i s) ω)) hg
  obtain ⟨R, hR⟩ := jrowQ hJ m' i q
  funext e
  have h1 : (_root_.YMFlow.Covariance.Zsum p m' Z ω) e =
      (_root_.YMFlow.Covariance.Zsum p m' (fun t => Z (Fin.castAdd i' t)) ω) e +
        ∑ s : Fin i', (Jmulti p m' (i + s)).act (Z (Fin.natAdd i s) ω) e := by
    unfold _root_.YMFlow.Covariance.Zsum
    rw [Fin.sum_univ_add]
    rfl
  have h2 : (Jmulti p m' i).act
      (_root_.YMFlow.Covariance.Zsum p (m' + i) (fun s => Z (Fin.natAdd i s)) ω) e =
      ∑ s : Fin i', (Jmulti p m' (i + s)).act (Z (Fin.natAdd i s) ω) e := by
    have := congrFun (act_sum_fin hR (Finset.univ : Finset (Fin i')) hCB hb) e
    refine this.trans (Finset.sum_congr rfl fun s _ => ?_)
    obtain ⟨CBs, qs, hBs⟩ := hω s
    obtain ⟨R1, hR1⟩ := jrowQ hJ m' i qs
    obtain ⟨R2, hR2⟩ := jrowQ hJ (m' + i) s qs
    rw [Jmulti_add hJ.hb hJ.hc hJ.hC hJ.hL m' i s]
    exact (comp_act hR1 hR2 _ (GrowsPoly.const_nonneg hBs) hBs e).symm
  simp only [Pi.add_apply]
  rw [h1, h2]

theorem realization_left {p : BlockParams} {m' i i' : ℕ} {μ : Measure Ω₀}
    {Z : Fin (i + i') → Ω₀ → Field ℤ (Lie N)}
    (hZ : _root_.YMFlow.Covariance.Realization p m' (i + i') μ Z) :
    _root_.YMFlow.Covariance.Realization p m' i μ (fun t => Z (Fin.castAdd i' t)) := by
  refine ⟨hZ.1, hZ.2.1.precomp (Fin.castAdd_injective _ _), fun t => ?_⟩
  exact hZ.2.2 (Fin.castAdd i' t)

theorem realization_right {p : BlockParams} {m' i i' : ℕ} {μ : Measure Ω₀}
    {Z : Fin (i + i') → Ω₀ → Field ℤ (Lie N)}
    (hZ : _root_.YMFlow.Covariance.Realization p m' (i + i') μ Z) :
    _root_.YMFlow.Covariance.Realization p (m' + i) i' μ (fun s => Z (Fin.natAdd i s)) := by
  refine ⟨hZ.1, hZ.2.1.precomp (Fin.natAdd_injective _ _), fun s => ?_⟩
  have := hZ.2.2 (Fin.natAdd i s)
  simp only [Fin.val_natAdd, ← Nat.add_assoc] at this
  exact this

theorem indep_blocks {p : BlockParams} {m' i i' : ℕ} {μ : Measure Ω₀}
    {Z : Fin (i + i') → Ω₀ → Field ℤ (Lie N)}
    (hZ : _root_.YMFlow.Covariance.Realization p m' (i + i') μ Z) :
    IndepFun (_root_.YMFlow.Covariance.Zsum p m' (fun t => Z (Fin.castAdd i' t)))
      (_root_.YMFlow.Covariance.Zsum p (m' + i) (fun s => Z (Fin.natAdd i s))) μ := by
  classical
  set S : Finset (Fin (i + i')) := Finset.univ.filter fun t => t.val < i with hS
  set T : Finset (Fin (i + i')) := Finset.univ.filter fun t => i ≤ t.val with hT
  have hST : Disjoint S T := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    omega
  have hind := hZ.2.1.indepFun_finset S T hST fun t => (hZ.2.2 t).1
  have hmS : ∀ t : Fin i, Fin.castAdd i' t ∈ S := fun t => by simp [hS]
  have hmT : ∀ s : Fin i', Fin.natAdd i s ∈ T := fun s => by simp [hT]
  let φ1 : (S → Field ℤ (Lie N)) → Field ℤ (Lie N) := fun g e =>
    ∑ t : Fin i, (Jmulti p m' t).act (g ⟨Fin.castAdd i' t, hmS t⟩) e
  let φ2 : (T → Field ℤ (Lie N)) → Field ℤ (Lie N) := fun g e =>
    ∑ s : Fin i', (Jmulti p (m' + i) s).act (g ⟨Fin.natAdd i s, hmT s⟩) e
  have hφ1 : Measurable φ1 := measurable_pi_lambda _ fun e =>
    Finset.measurable_sum _ fun t _ =>
      (Lib.Misc.measurable_act (Jmulti p m' t) e).comp (measurable_pi_apply _)
  have hφ2 : Measurable φ2 := measurable_pi_lambda _ fun e =>
    Finset.measurable_sum _ fun s _ =>
      (Lib.Misc.measurable_act (Jmulti p (m' + i) s) e).comp (measurable_pi_apply _)
  exact hind.comp hφ1 hφ2

/-- The semigroup law, from a realization of `Z_{m',i+i'}` for which Statement 4.15 holds. -/
theorem semigroup_real {p : BlockParams} {c C : ℝ} (hJ : JHyp p c C)
    (hMo : _root_.YMFlow.Facts.Gauss.MomentStmt) {RG : ℝ} (hRG : ∀ m, RowQ (Gseq p m) 0 RG)
    {Ccov : ℝ} {m' i i' : ℕ} {μ : Measure Ω₀} {Z : Fin (i + i') → Ω₀ → Field ℤ (Lie N)}
    (hZ : _root_.YMFlow.Covariance.Realization p m' (i + i') μ Z)
    (hCov : ∀ (m j : ℕ) (Z' : Fin j → Ω₀ → Field ℤ (Lie N)),
      _root_.YMFlow.Covariance.Realization p m j μ Z' →
        _root_.YMFlow.Covariance.Body p Ccov m j μ Z')
    {d : ℕ} {P Q : Poly N d} {ν ν' : ℝ} (hν : 0 < ν) (hν' : 0 < ν') (hP : P.wnorm ν ≠ ⊤)
    (hQ' : Q.wnorm ν' ≠ ⊤) (hQ : ∀ B, GrowsPoly B → Jexp p m' i P B = Q.eval B)
    {B : Field ℤ (Lie N)} (hB : GrowsPoly B) :
    Jexp p (m' + i) i' Q B = Jexp p m' (i + i') P B := by
  haveI : IsProbabilityMeasure μ := hZ.1
  obtain ⟨V1, hV1⟩ := covMulti_diag_bound hJ.hb hJ.hc hJ.hC hJ.hL hRG i
  obtain ⟨V2, hV2⟩ := covMulti_diag_bound hJ.hb hJ.hc hJ.hC hJ.hL hRG i'
  obtain ⟨V, hV⟩ := covMulti_diag_bound hJ.hb hJ.hc hJ.hC hJ.hL hRG (i + i')
  obtain ⟨-, hY1, -⟩ := hCov _ _ _ (realization_left hZ)
  obtain ⟨-, hY2, -⟩ := hCov _ _ _ (realization_right hZ)
  obtain ⟨-, hY, -⟩ := hCov _ _ _ hZ
  -- almost sure growth of the blocks `Z_{i+s}`
  have hgrow : ∀ᵐ ω ∂μ, ∀ s : Fin i', GrowsPoly (Z (Fin.natAdd i s) ω) := by
    rw [ae_all_iff]
    intro s
    have hZs := hZ.2.2 (Fin.natAdd i s)
    refine ae_growsPoly hZs.1 (gauss_momBound hMo hZs (V := RG) fun e a => ?_)
    have := (hRG (m' + ↑(Fin.natAdd i s))).entry_le e e
    simpa [scalarCov] using (le_abs_self _).trans this
  refine semigroup_abs hJ hMo (V1 := V1) (V2 := V2) (V := V) (fun e => (le_abs_self _).trans (hV1 m' e))
    (fun e => (le_abs_self _).trans (hV2 _ e)) (fun e => (le_abs_self _).trans (hV m' e)) hY1 hY2 hY
    (indep_blocks hZ) ?_ hν hν' hP hQ' hQ hB
  filter_upwards [hgrow] with ω hω
  exact zsum_split hJ m' i i' hω

end YMFlow.M1.ManySteps
