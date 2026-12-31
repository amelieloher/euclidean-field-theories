module

public import SigmaModel.Proofs.Exp.CentreMean.Jets
public import SigmaModel.Proofs.Exp.CentreMean.Geometry
public import SigmaModel.Proofs.Exp.CentreMean.Kernels
import SigmaModel.Proofs.Lift.FlatScore.BlockMean
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! Affine row estimates used in CentreMean, L1324, L1342 and L1361. -/

public section

namespace SigmaModel.ExpCentreMean

open ContinuousLinearMap

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem RotationBound.weighted {I : Type*} (S : Finset I) (c : I → ℝ) (f : I → E → F)
    {a B : ℝ} (ha : 0 ≤ a) (_hs : ∀ i ∈ S, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (hb : ∀ i ∈ S, c i ≠ 0 → RotationBound (f i) a)
    (hB : ∑ i ∈ S, |c i| ≤ B) :
    RotationBound (fun z => ∑ i ∈ S, c i • f i z) (B*a) := by
  have h : ∀ i ∈ S, RotationBound (fun z => c i • f i z) (|c i| * a) := by
    intro i hi
    by_cases hc : c i = 0
    · simpa [hc] using (RotationBound.zero (E := E) (F := F))
    · exact (hb i hi hc).scale _
  refine (RotationBound.sum h).le ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hB ha

theorem sum_subtype_abs {I : Type} (S : Finset I) (c : I → ℝ) :
    ∑ i : S, |c i| = ∑ i ∈ S, |c i| := by
  rw [Finset.sum_subtype S (fun _ => Iff.rfl)]

variable {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem parent_mean {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag) (hc : X.T.IsCoarse X.g X.T')
    (V : Config G' n) (Y : G') :
    X.chosen (fun _ => none) (X.parent V) Y = V Y := by
  have hm : X.g.mean (fun k => (X.parent V (X.T.siteOf X.g X.T' Y k) : Amb n)) = V Y := by
    unfold StepGrid.mean
    calc
      _ = ∑ k ∈ X.g.block, X.g.weight k • (V Y : Amb n) := by
        apply Finset.sum_congr rfl
        intro k hk
        change X.g.weight k • (V (X.T.blockOf X.g X.T' (X.T.siteOf X.g X.T' Y k)) : Amb n) = _
        rw [LiftFlatScore.blockOf_siteOf hg.lawful X.T X.T' hc Y hk]
      _ = _ := by
        have hw : ∑ k ∈ X.g.block, X.g.weight k = 1 := by
          rw [← Finset.sum_attach]
          exact ObsEnergy.grid_weight_sum hg
        rw [← Finset.sum_smul, hw, one_smul]
  simp [StepOn.chosen, hm]

variable {m : ℕ} (A : Fin m → G' → Skew n)

@[expose] def spin (z : Fin m → ℝ) := rotateSpins A z s.V

private def fineDiff (e : EdgeOf G) (z : Fin m → ℝ) : Amb n :=
  X.T.diff (X.parent (spin s A z)) e

private def coarseDiff (e : EdgeOf G') (z : Fin m → ℝ) : Amb n :=
  X.T'.diff (spin s A z) e

private def fineRow (h : RowOf G ⊕ G') (z : Fin m → ℝ) : Amb n :=
  match h with
  | Sum.inl (i,e) => if i = 0 then √X.S.c₀ • fineDiff X s A e z else
      ∑ f ∈ X.edges s.B, X.ker.root e f • fineDiff X s A f z
  | Sum.inr _ => 0

private def coarseRow (r : RowOf G') (z : Fin m → ℝ) : Amb n :=
  if r.1 = 0 then √X.S.c₀ • coarseDiff X s A r.2 z else
    ∑ f ∈ X.T'.bondsIn s.B, X.ker.root' r.2 f • coarseDiff X s A f z

@[expose] def fixedCoord (x : G) (z : Fin m → ℝ) : Amb n :=
  X.cutA (X.turnSq (spin s A z) s.q x) • X.coord (spin s A z) s.q x

private theorem affine_formula {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m)
    (z : Fin m → ℝ) :
    X.affine {s with V := spin s A z} h =
      fineRow X s A h z -
        ∑ r : Fin 2 × X.T'.bondsIn s.B, X.ker.isoM h (r.1,r.2) •
          coarseRow X s A (r.1,r.2) z +
        ∑ x ∈ X.fixed s.B s.m, X.rowK h x • fixedCoord X s A x z := by
  classical
  have hm := parent_mean X hg hc (spin s A z)
  have hmem := (Finset.mem_filter.mp hh).1
  have hz (r : Fin 2 × X.T'.bondsIn s.B) :
      (X.quad s.B (X.parent (spin s A z)) (spin s A z)).ζ r =
        coarseRow X s A (r.1,r.2) z := by
    by_cases hi : r.1 = 0
    · simp [EnergyData.ζ, EnergyData.Long, coarseRow, hi, StepOn.quad, StepOn.energyIn, coarseDiff]
    · simp [EnergyData.ζ, EnergyData.X', coarseRow, hi, StepOn.quad, StepOn.energyIn, coarseDiff]
      exact Finset.sum_attach (X.T'.bondsIn s.B)
        (fun f => X.ker.root' r.2 f • X.T'.diff (spin s A z) f)
  cases h with
  | inl r =>
    rcases r with ⟨i,e⟩
    have he : e ∈ X.edges s.B := by simpa using hmem
    simp only [StepOn.affine, StepOn.phys, he, dite_true, fineRow]
    congr 1
    · congr 1
      · unfold EnergyData.X
        split_ifs <;> simp [StepOn.quad, StepOn.energyIn, fineDiff, spin]
        exact Finset.sum_attach (X.edges s.B)
          (fun f => X.ker.root e f • X.T.diff (X.parent (rotateSpins A z s.V)) f)
      · unfold EnergyData.zw
        exact Finset.sum_congr rfl fun r _ => by rw [hz]; rfl
    · exact Finset.sum_congr rfl fun x _ => by simp [fixedCoord, spin, mul_smul]
  | inr Y =>
    have hY : Y ∈ s.B := by simpa using hmem
    simp only [StepOn.affine, StepOn.phys, hY, dite_true, fineRow]
    congr 1
    · congr 1
      · simp [StepOn.quad, StepOn.energyIn, hm]
      · unfold EnergyData.zw
        exact Finset.sum_congr rfl fun r _ => by rw [hz]; rfl
    · exact Finset.sum_congr rfl fun x _ => by simp [fixedCoord, spin, mul_smul]

private theorem fineDiff_smooth (e : EdgeOf G) :
    ContDiff ℝ (⊤ : ℕ∞) (fineDiff X s A e) :=
  (rotatedSpin_smooth A s.V _).sub (rotatedSpin_smooth A s.V _)

private theorem coarseDiff_smooth (e : EdgeOf G') :
    ContDiff ℝ (⊤ : ℕ∞) (coarseDiff X s A e) :=
  (rotatedSpin_smooth A s.V _).sub (rotatedSpin_smooth A s.V _)

private theorem fineRow_smooth (h : RowOf G ⊕ G') :
    ContDiff ℝ (⊤ : ℕ∞) (fineRow X s A h) := by
  cases h with
  | inl r =>
    rcases r with ⟨i,e⟩
    change ContDiff ℝ (⊤ : ℕ∞) (fun z =>
      if i = 0 then √X.S.c₀ • fineDiff X s A e z else
        ∑ f ∈ X.edges s.B, X.ker.root e f • fineDiff X s A f z)
    split_ifs
    · exact (fineDiff_smooth X s A e).const_smul _
    · exact ContDiff.sum fun f _ => (fineDiff_smooth X s A f).const_smul _
  | inr Y => exact contDiff_const

private theorem coarseRow_smooth (r : RowOf G') :
    ContDiff ℝ (⊤ : ℕ∞) (coarseRow X s A r) := by
  unfold coarseRow
  split_ifs
  · exact (coarseDiff_smooth X s A r.2).const_smul _
  · exact ContDiff.sum fun f _ => (coarseDiff_smooth X s A f).const_smul _

private theorem fixedCoord_smooth (x : G) :
    ContDiff ℝ (⊤ : ℕ∞) (fixedCoord X s A x) := by
  have h := cutCoord_smooth (rotatedSpin_smooth A s.V (X.T.blockOf X.g X.T' x))
    (s.q x) (X.Kc * X.u)
  convert h using 1
  funext z
  simp [fixedCoord, StepOn.cutA, StepOn.turnSq, StepOn.coord, StepOn.parent, spin, mul_assoc]

theorem affine_smooth {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag) (hc : X.T.IsCoarse X.g X.T')
    {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => X.affine {s with V := spin s A z} h) := by
  simp only [affine_formula X s A hg hc hh]
  exact ((fineRow_smooth X s A h).sub
    (ContDiff.sum fun r _ => (coarseRow_smooth X s A (r.1,r.2)).const_smul _)).add
      (ContDiff.sum fun x _ => (fixedCoord_smooth X s A x).const_smul _)

variable {B : ℝ} (hB : 1 ≤ B) (hK : KernelBudgets X B)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hu : 0 < X.u) (hw : 0 < X.u') (hwU : X.u' ≤ 2 * X.u) (hw' : 8 * X.u' ≤ 1)
    (hm : m ≤ 8) (hA : ∀ i x v,
      ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m) {o : G'}
    (hnear : PlaceWithin X.T (X.M / 20 : ℝ)
      (X.g.blockPlace (X.T'.lift o)) (affinePlace X h))
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))

include hg hc hM hw hwU hw' hm hA hh hnear hgood in
private theorem fineDiff_bound {e : EdgeOf G}
    (he : PlaceWithin X.T (cutRange X.M) (affinePlace X h) (X.T.bondPlace e)) :
    RotationBound (fineDiff X s A e) (96 * X.u) := by
  have hp := parent_chord_near_row X s hg hc hM hh hnear hgood he hw.le
  have hb := rotatedSpin_diff A s.V (X.T.blockOf X.g X.T' (X.T.tip e))
    (X.T.blockOf X.g X.T' e.1) hw hw' hm hA
  apply hb.le
  rw [norm_sub_rev]
  change ‖(X.parent s.V e.1 : Amb n) - X.parent s.V (X.T.tip e)‖ + 16 * X.u' ≤ _
  linarith

include hg hc hM hw hwU hw' hm hA hh hnear hgood in
private theorem coarseDiff_bound {e : EdgeOf G'}
    (he : PlaceWithin X.T (2 * cutRange X.M : ℝ) (affinePlace X h) (outputPlace X e)) :
    RotationBound (coarseDiff X s A e) (40 * X.u) := by
  have hp := coarse_chord_near_row X s hg hc hM hh hnear hgood he
  have hb := rotatedSpin_diff A s.V (X.T'.tip e) e.1 hw hw' hm hA
  apply hb.le
  change ‖X.T'.diff s.V e‖ + 16 * X.u' ≤ _
  linarith

include hB hK hg hc hM hu hw hwU hw' hm hA hh hnear hgood in
private theorem fineRow_bound (hc₀ : X.S.c₀ ≤ 1) :
    RotationBound (fineRow X s A h) (96 * B * X.u) := by
  cases h with
  | inl r =>
    rcases r with ⟨i,e⟩
    change RotationBound (fun z =>
      if i = 0 then √X.S.c₀ • fineDiff X s A e z else
        ∑ f ∈ X.edges s.B, X.ker.root e f • fineDiff X s A f z) _
    split_ifs
    · have hself : PlaceWithin X.T (cutRange X.M) (affinePlace X (Sum.inl (i,e)))
          (X.T.bondPlace e) := ⟨0, map_zero _, by simp [affinePlace, rowPlace, euclNorm]⟩
      have hb := fineDiff_bound X s A hg hc hM hw hwU hw' hm hA hh hnear hgood hself
      have hs : √X.S.c₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hc₀
      refine (hb.scale _).le ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith
    · have hb := RotationBound.weighted (X.edges s.B) (X.ker.root e) (fineDiff X s A)
        (by positivity : 0 ≤ 96 * X.u) (fun f _ => fineDiff_smooth X s A f)
        (fun f _ hf => fineDiff_bound X s A hg hc hM hw hwU hw' hm hA hh hnear hgood
          (fineRoot_within X hf)) (hK.root e _)
      exact hb.le (by ring_nf; exact le_rfl)
  | inr Y => exact RotationBound.zero.le (by positivity)

include hB hK hg hc hM hu hw hwU hw' hm hA hh hnear hgood in
private theorem coarseRow_bound (hc₀ : X.S.c₀ ≤ 1) {r : RowOf G'}
    (hr : PlaceWithin X.T (cutRange X.M) (affinePlace X h) (outputPlace X r.2)) :
    RotationBound (coarseRow X s A r) (40 * B * X.u) := by
  unfold coarseRow
  split_ifs
  · have hb := coarseDiff_bound X s A hg hc hM hw hwU hw' hm hA hh hnear hgood
      (hr.mono (by linarith [Nat.cast_nonneg (α := ℝ) (cutRange X.M)]))
    have hs : √X.S.c₀ ≤ 1 := by simpa using Real.sqrt_le_sqrt hc₀
    refine (hb.scale _).le ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
  · have hb := RotationBound.weighted (X.T'.bondsIn s.B) (X.ker.root' r.2)
      (coarseDiff X s A) (by positivity : 0 ≤ 40 * X.u)
      (fun f _ => coarseDiff_smooth X s A f)
      (fun f _ hf => coarseDiff_bound X s A hg hc hM hw hwU hw' hm hA hh hnear hgood
        ((hr.trans (coarseRoot_within X hc hf)).mono (by ring_nf; exact le_rfl)))
      (hK.root' r.2 _)
    exact hb.le (by ring_nf; exact le_rfl)


include hK in
private theorem isoM_sum_bound :
    ∑ r : Fin 2 × X.T'.bondsIn s.B, |X.ker.isoM h (r.1,r.2)| ≤ B := by
  classical
  rw [Fintype.sum_prod_type]
  have he : (∑ i : Fin 2, ∑ e : X.T'.bondsIn s.B, |X.ker.isoM h (i,e)|) =
      ∑ r ∈ (Finset.univ : Finset (Fin 2)) ×ˢ X.T'.bondsIn s.B, |X.ker.isoM h r| := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => sum_subtype_abs _ (fun e => X.ker.isoM h (i,e))
  rw [he]
  exact hK.isoM h _

include hB hK hg hc hM hu hw hwU hw' hm hA hh hnear hgood in
theorem affine_bound {Ag : ℕ → ℝ} (hg' : X.g.IsRegular Ag) (hc₀ : X.S.c₀ ≤ 1)
    (hKc : 1 ≤ X.Kc) {D : ℝ} (hD : 1 ≤ D)
    (hcut : ∀ x : G, RotationBound (fixedCoord X s A x) (D * X.Kc * X.u)) :
    RotationBound (fun z => X.affine {s with V := spin s A z} h)
      ((96 * B + 40 * B * B + B * D * X.Kc) * X.u) := by
  have hf := fineRow_bound X s A hB hK hg hc hM hu hw hwU hw' hm hA hh hnear hgood hc₀
  have hco := RotationBound.weighted
    (Finset.univ : Finset (Fin 2 × X.T'.bondsIn s.B))
    (fun r => X.ker.isoM h (r.1,r.2)) (fun r => coarseRow X s A (r.1,r.2))
    (by positivity : 0 ≤ 40 * B * X.u)
    (fun r _ => coarseRow_smooth X s A (r.1,r.2))
    (fun r _ hr => coarseRow_bound X s A hB hK hg hc hM hu hw hwU hw' hm hA hh hnear hgood
      hc₀ (isoM_within X hc hr))
    (isoM_sum_bound X s hK)
  have hfix := RotationBound.weighted (X.fixed s.B s.m) (X.rowK h) (fixedCoord X s A)
    (by positivity : 0 ≤ D * X.Kc * X.u) (fun x _ => fixedCoord_smooth X s A x)
    (fun x _ _ => hcut x) (hK.row h _)
  simp only [affine_formula X s A hg' hc hh]
  exact ((hf.sub hco).add hfix).le (by ring_nf; exact le_rfl)

end

end SigmaModel.ExpCentreMean
