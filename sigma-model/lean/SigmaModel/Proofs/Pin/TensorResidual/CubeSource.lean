module

public import SigmaModel.Proofs.Pin.TensorResidual.CubeKernel
public import SigmaModel.Proofs.Pin.SourceModerate.Proof

/-! Polynomial jets of the full vector source on the original output cube,
L4409–L4411. Physical coefficients are differentiated before clipping. -/

public section

open scoped Matrix RealInnerProductSpace Topology
namespace SigmaModel.PinTensorResidual

open Bg LiftFlatScore LiftUncutSmoothProof PinSourceModerateProof Filter
noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

private abbrev sourceOuter (e : Sph n) (V : Config (Coarse D) n)
    (S : PinSource (Coarse D) n) (a : D.InputCoord) (u : AmbientPair D) : ℝ :=
  ((spinNoise D.strength)⁻¹ • spinProj (V (D.chart.parent a.1))
    (liftGenerator (ambientSource (ambientUncut D e) V S u) a.1
      (u (Sum.inl a.1))) : Amb n) a.2

private theorem ambient_source_smooth (e : Sph n) (q : Config (Fine D) n)
    (V : Config (Coarse D) n) (S : PinSource (Coarse D) n) (x : LiftLabel (Fine D) n)
    (hG : ∀ i j, ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e i j)
      (ambientConfig (Sum.elim q V))) :
    ContDiffAt ℝ (⊤ : ENat) (fun u => ambientSource (ambientUncut D e) V S u x)
      (ambientConfig (Sum.elim q V)) := by
  apply contDiffAt_infty.mpr
  intro r
  obtain ⟨C, _, hjet⟩ := ambientSource_jet n r
  let p := ambientConfig (Sum.elim q V)
  let t (i : LiftLabel (Fine D) n) (j : LiftLabel (Coarse D) n) (k : ℕ) :=
    ‖iteratedFDeriv ℝ k (ambientUncut D e i j) p‖
  let B := 1 + ∑ i, ∑ j, ∑ k ∈ Finset.range (r+2), t i j k
  have hB : 1 ≤ B := le_add_of_nonneg_right (by dsimp [t]; positivity)
  have hj i j : LiftFlatScore.JetAt (r+1) (ambientUncut D e i j) p B := by
    refine ⟨(hG i j).of_le (by simp), fun k hk => ?_⟩
    calc
      _ ≤ ∑ l ∈ Finset.range (r+2), t i j l :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
      _ ≤ ∑ l, ∑ k ∈ Finset.range (r+2), t i l k :=
        Finset.single_le_sum (f := fun l => ∑ k ∈ Finset.range (r+2), t i l k)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ l, ∑ j, ∑ k ∈ Finset.range (r+2), t l j k :=
        Finset.single_le_sum (f := fun l => ∑ j, ∑ k ∈ Finset.range (r+2), t l j k)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
      _ ≤ B := by dsimp [B]; linarith
  exact (hjet (Fine D) (Coarse D) (ambientUncut D e) q V S x B hB hj).smooth

private theorem outer_smooth (e : Sph n) (q : Config (Fine D) n)
    (V : Config (Coarse D) n) (S : PinSource (Coarse D) n) (a : D.InputCoord)
    (hG : ∀ i j, ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e i j)
      (ambientConfig (Sum.elim q V))) :
    ContDiffAt ℝ (⊤ : ENat) (sourceOuter D e V S a)
      (ambientConfig (Sum.elim q V)) := by
  let p := ambientConfig (Sum.elim q V)
  have hs i := ambient_source_smooth D e q V S i hG
  have hgen : ContDiffAt ℝ (⊤ : ENat) (fun u =>
      liftGenerator (ambientSource (ambientUncut D e) V S u) a.1 (u (Sum.inl a.1))) p := by
    simp only [liftGenerator, sum_apply, smul_apply]
    exact ContDiffAt.sum fun τ _ => (hs (a.1,τ)).smul
      ((planeGenerator τ).contDiff.contDiffAt.comp p (contDiffAt_apply ℝ (Amb n) (Sum.inl a.1) p))
  let P := (EuclideanSpace.proj a.2).comp (projection (V (D.chart.parent a.1)))
  have h₁ := (projection (V (D.chart.parent a.1))).contDiff.contDiffAt.comp p hgen
  have h₂ := h₁.const_smul (spinNoise D.strength)⁻¹
  let P₁ := EuclideanSpace.proj (𝕜 := ℝ) a.2
  exact P₁.contDiff.contDiffAt.comp p h₂

private theorem compact_pairs (V : Config (Coarse D) n) :
    IsCompact {q : Config (Fine D) n |
      ∀ x, ‖spinProj (V (D.chart.parent x)) (q x : Amb n)‖ ≤ 1/2} := by
  let _ : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp
    (isCompact_sphere (0 : Amb n) 1)
  apply IsClosed.isCompact
  rw [show {q : Config (Fine D) n |
      ∀ x, ‖spinProj (V (D.chart.parent x)) (q x : Amb n)‖ ≤ 1/2} =
      ⋂ x : Fine D, {q | ‖spinProj (V (D.chart.parent x)) (q x : Amb n)‖ ≤ 1/2} by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
  exact isClosed_iInter fun x => isClosed_le
    (((projection (V (D.chart.parent x))).continuous.comp
      (continuous_subtype_val.comp (continuous_apply x))).norm) continuous_const

/-- The clipped source has polynomial jets of every fixed order, on the whole
input space, using the compact range of the readout. -/
theorem cube_source_polynomial (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hl : D.IsLocal φ A F σpoly Bpoly d Cjet) (hupper : D.upper = C)
    (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (hns : (n:ℝ) ≤ Real.log D.strength)
    (e : Sph n) (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength ^ 45)
    (S : PinSource (Coarse D) n) (a : D.InputCoord) :
    HasPolynomialJets (fun z => D.pinChartSource (D.chart.outputAt e w) S z a) := by
  let V := D.chart.outputAt e w
  let Q := fun z => ambientConfig (Sum.elim (D.chart.read V z) V)
  let T := {q : Config (Fine D) n | ∀ x, ‖spinProj (V (D.chart.parent x))
    (q x : Amb n)‖ ≤ 1/2}
  let R := fun q : Config (Fine D) n => ambientConfig (Sum.elim q V)
  have hR : Continuous R := by
    apply continuous_pi
    intro i
    cases i with
    | inl x => exact continuous_subtype_val.comp (continuous_apply x)
    | inr y => exact (continuous_const : Continuous (fun _ : Config (Fine D) n => (V y : Amb n)))
  have hV := cube_output D hr e w hw
  have hraw : RawReady D :=
    ⟨hr, raw_cov_posDef D c C hc hcC hupper hspec, raw_polynomial_jets D hn hr hl⟩
  have hG (q : Config (Fine D) n) (hq : q ∈ T) i j :
      ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e i j) (R q) :=
    cube_kernel_smooth D hn hr hc hcC hl hupper hspec hns e w hw q hq i j
  have htrace (z : D.InputCoord → ℝ) :
      sourceOuter D e V S a (Q z) = D.pinChartSource V S z a := by
    let q := D.chart.read V z
    have hq : q ∈ T := fun x => (read_small D hr V z x).2
    have hs i := ambientSource_trace (ambientUncut D e) D.uncut q V S i
      (fun i j => (hG q hq i j).differentiableAt (by simp))
      (fun i j => positive_kernel_germ D hraw e q V hV.positive
        (fun x => (read_small D hr V z x).1) i j)
    change ((spinNoise D.strength)⁻¹ • spinProj (V (D.chart.parent a.1))
      (liftGenerator (ambientSource (ambientUncut D e) V S (Q z)) a.1 (q a.1)) : Amb n)
      a.2 = _
    rw [show ambientSource (ambientUncut D e) V S (Q z) = pinSource D.uncut q V S from
      funext hs]
    rfl
  rw [show (fun z => D.pinChartSource V S z a) = sourceOuter D e V S a ∘ Q from
    funext fun z => (htrace z).symm]
  apply LiftUncut.polynomialJets_compact ((compact_pairs D V).image hR)
    (fun z => ⟨D.chart.read V z, fun x => (read_small D hr V z x).2, rfl⟩)
  · intro r
    obtain ⟨B,hB,h⟩ := read_jets n r
    exact ⟨B, by linarith, h L D hr V⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact outer_smooth D e q V S a (hG q hq)

private theorem label_count (n L : ℕ) [NeZero L] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (D : LiftStepData n L), ChartReady D →
      labelCount D ≤ A * D.strength ^ 80 := by
  let P := (Fintype.card (RotPlane n) : ℝ)
  let A := 1 + 4 * L^2 * P + 4 * P
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA : 1 ≤ A := by dsimp [A]; linarith [show 0 ≤ 4 * L^2 * P by positivity]
  refine ⟨A, hA, ?_⟩
  intro D h
  obtain ⟨hc₁, hc₂⟩ := LiftFlat.auxiliary_card (L := L) h.hs
  have hb := h.hb
  have hlog : Real.log D.strength ^ 80 ≤ D.strength ^ 80 :=
    pow_le_pow_left₀ (by linarith [h.hs]) (Real.log_le_self h.positive.le) _
  unfold labelCount
  rw [show Fintype.card (LiftLabel (Fine D) n) =
      Fintype.card (Fine D) * Fintype.card (RotPlane n) from Fintype.card_prod _ _,
    show Fintype.card (LiftLabel (Coarse D) n) =
      Fintype.card (Coarse D) * Fintype.card (RotPlane n) from Fintype.card_prod _ _,
    Nat.cast_mul, Nat.cast_mul]
  change 1 + (Fintype.card (Fine D) : ℝ)*P + (Fintype.card (Coarse D) : ℝ)*P ≤ _
  calc
    _ ≤ D.strength^80 + (4*L^2*D.strength^80)*P + (4*D.strength^80)*P := by
      apply add_le_add
      · apply add_le_add (one_le_pow₀ hb)
        exact mul_le_mul_of_nonneg_right (hc₁.trans (by gcongr)) hP
      · exact mul_le_mul_of_nonneg_right (hc₂.trans (by gcongr)) hP
    _ = _ := by dsimp [A]; ring

/-- The first four (or any fixed number of) source jets have a strength
exponent chosen before either inverse order, throughout the output cube. -/
theorem cube_source_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) :
    ∃ E : ℕ, ∀ J (Cjet : ℕ → ℝ), ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → ChartReady D → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e (w : D.OutputCoord → ℝ), ‖w‖ ≤ Real.log D.strength ^ 45 →
      ∀ S a z, LiftFlatScore.JetAt r
        (fun z => D.pinChartSource (D.chart.outputAt e w) S z a) z (K * D.strength^E) := by
  obtain ⟨E,hE⟩ := cube_kernel_jets n L (r+1) hn hL φ A F σpoly Bpoly d c C hc hcC hσ
  obtain ⟨Q,hQ,hjet⟩ := chart_source_jet n r
  obtain ⟨N,hN,hcard⟩ := label_count n L
  refine ⟨80+2*E+1, fun J Cjet => ?_⟩
  obtain ⟨K,b₀,hK,hb₀,huncut⟩ := hE J Cjet
  let K' := max 1 K
  have hK' : 1 ≤ K' := le_max_left _ _
  refine ⟨Q*N*K'^2,b₀,by positivity,hb₀,?_⟩
  intro D hb hr hJ hl hupper hspec e w hw S a z
  let V := D.chart.outputAt e w
  have hV := cube_output D hr e w hw
  have hraw : RawReady D :=
    ⟨hr, raw_cov_posDef D c C hc hcC hupper hspec, raw_polynomial_jets D hn hr hl⟩
  let B := K' * D.strength^E
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hK' (one_le_pow₀ hr.hb)
  have hG (y : D.InputCoord → ℝ) i j : LiftFlatScore.JetAt (r+1) (ambientUncut D e i j)
      (ambientConfig (Sum.elim (D.chart.read V y) V)) B :=
    (huncut D hb hr hJ hl hupper hspec e w hw _ (fun x => (read_small D hr V y x).2)
      i j).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr.positive.le _))
  have htrace (y : D.InputCoord → ℝ) (i : LiftLabel (Fine D) n) :
      ambientSource (ambientUncut D e) V S (ambientConfig (Sum.elim (D.chart.read V y) V)) i =
        pinSource D.uncut (D.chart.read V y) V S i :=
    ambientSource_trace _ _ _ _ _ _
      (fun i j => (hG y i j).smooth.differentiableAt (by simp))
      (fun i j => positive_kernel_germ D hraw e _ V hV.positive
        (fun x => (read_small D hr V y x).1) i j)
  have h := hjet L D hr (ambientUncut D e) V S htrace z B hB (hG z) a
  refine h.mono ?_
  calc
    _ ≤ Q*(N*D.strength^80)*B^2*D.strength := by
      have hb' := hr.positive.le
      gcongr
      exact hcard D hr
    _ = _ := by
      dsimp [B]
      rw [mul_pow, ← pow_mul, pow_add, pow_add, pow_one]
      ring

end
end SigmaModel.PinTensorResidual
