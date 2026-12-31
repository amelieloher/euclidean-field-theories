module

public import SigmaModel.Proofs.Cost.PathLength.LengthCore
public import SigmaModel.Proofs.Cost.PathLength.AngularMoment

/-!
# Applying angular estimates to one step, L5055–L5059 and L5074–L5077
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator
open Classical

namespace SigmaModel.CostPathLength.HistoryPath

variable {n J : ℕ} {X : TorusChain} (D : HistoryPath X n J)

theorem cellError_continuous (l h : ℕ) (hk : l + h ≤ J) (x : X.Grp 0) :
    Continuous (D.cellError l h hk x) := by
  apply directionError_continuous
  · unfold spin costAncestorSpin
    exact (continuous_apply _).comp (continuous_apply _)
  · intro y
    exact (continuous_apply _).comp (continuous_apply _)

/-- Directional error in an arbitrary parent cell, using the chord and tensor
inputs at the required moments. -/
theorem cellError_bound [IsProbabilityMeasure D.μ] (l h : ℕ) (hk : l + h ≤ J)
    (p T K γ : ℝ) (hp : 1 ≤ p) (hT : 0 ≤ T) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hb : 1 ≤ D.B (l + h))
    (hα' : D.B (l + h) / D.B l ≤ 1)
    (hratio : 1 - D.B (l + h) / D.B l ≤ 4 * γ * D.B (l + h) ^ (-(1 / 3 : ℝ)))
    (hdepth : (h : ℝ) ≤ 2 * D.B (l + h) ^ (2 / 3 : ℝ))
    (ht : ∀ y : X.Grp (l + h),
      let S := Finset.univ.filter (fun x => X.liftAncestor D.g l h x = y)
      let α := D.B (l + h) / D.B l
      eLpNorm (fun v =>
        let e : Amb n := v ⟨l + h, Nat.lt_succ_of_le hk⟩ y
        let P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec e e
        let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
          let u : Amb n := v ⟨l, by omega⟩ x
          Matrix.vecMulVec u u
        P * M * P - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P)
        (ENNReal.ofReal p) D.μ ≤
          ENNReal.ofReal (T * (1 + Real.log (D.B (l + h))) ^ 2 / D.B (l + h)))
    (hc : ∀ y : X.Grp l,
      eLpNorm (fun v => (v ⟨l, by omega⟩ y : Amb n) -
        v ⟨l + h, Nat.lt_succ_of_le hk⟩ (X.liftAncestor D.g l h y))
        (ENNReal.ofReal (4 * p)) D.μ ≤
          ENNReal.ofReal (K * Real.sqrt (h / D.B (l + h))))
    (x : X.Grp 0) :
    eLpNorm (D.cellError l h hk x) (ENNReal.ofReal p) D.μ ≤
      ENNReal.ofReal ((49 * T + (4 * γ) ^ 2 + 4 * K ^ 4) *
        D.B (l + h) ^ (-(2 / 3 : ℝ))) := by
  let S := D.children l h x
  let e (ω : X.LocHistory J n) := D.spin ω x (l + h)
  let v (y : S) (ω : X.LocHistory J n) := ω ⟨l, by omega⟩ y.val
  let α := D.B (l + h) / D.B l
  have hne : S.Nonempty := fibre_nonempty D.Lpos D.compatible l h hk _
  let _ : Nonempty S := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have he : Continuous e := by
    unfold e spin costAncestorSpin
    exact (continuous_apply _).comp (continuous_apply _)
  have hv (y : S) : Continuous (v y) := (continuous_apply _).comp (continuous_apply _)
  have hTensor : AEStronglyMeasurable
      (fun ω => directionTensor (e ω) (fun y => v y ω) α) D.μ :=
    (directionTensor_continuous e v α he hv).aestronglyMeasurable
  have hChord (y : S) : AEStronglyMeasurable
      (fun ω => (v y ω : Amb n) - (e ω : Amb n)) D.μ :=
    ((continuous_subtype_val.comp (hv y)).sub (continuous_subtype_val.comp he)).aestronglyMeasurable
  have ht' : eLpNorm (fun ω => directionTensor (e ω) (fun y => v y ω) α)
      (ENNReal.ofReal p) D.μ ≤
      ENNReal.ofReal (T * (1 + Real.log (D.B (l + h))) ^ 2 / D.B (l + h)) := by
    have hs (ω : X.LocHistory J n) : (∑ y : S,
        Matrix.vecMulVec (v y ω : Amb n) (v y ω : Amb n)) =
        ∑ y ∈ S, Matrix.vecMulVec (ω ⟨l, by omega⟩ y : Amb n)
          (ω ⟨l, by omega⟩ y : Amb n) :=
      by
        convert Finset.sum_coe_sort S (fun y => Matrix.vecMulVec
          (ω ⟨l, by omega⟩ y : Amb n) (ω ⟨l, by omega⟩ y : Amb n)) using 1
    simp only [directionTensor, Fintype.card_coe, e, spin, ancestorSpin_eq _ hk, α]
    convert ht (ancestorAt X D.g (l + h) x) using 1
    congr 1
    funext ω
    dsimp only
    rw [hs ω]
    rfl
  have hc' (y : S) : eLpNorm (fun ω => (v y ω : Amb n) - (e ω : Amb n))
      (ENNReal.ofReal (4 * p)) D.μ ≤ ENNReal.ofReal (K * Real.sqrt (h / D.B (l + h))) := by
    have hy := (Finset.mem_filter.mp y.property).2
    simpa only [v, e, spin, ancestorSpin_eq _ hk, hy] using hc y.val
  have h := directionError_moment e v α p hp
    (T * (1 + Real.log (D.B (l + h))) ^ 2 / D.B (l + h))
    (K * Real.sqrt (h / D.B (l + h))) (by positivity) (by positivity) hTensor hChord ht' hc'
  exact h.trans (ENNReal.ofReal_le_ofReal
    (angular_scale hb (Nat.cast_nonneg _) hγ hT hK hα' hratio hdepth))

/-- The two angular estimates restricted to the selected history and moment.
The geometry and history law are shared by every level. -/
structure AngularBounds (p T K : ℝ) : Prop where
  tensor : ∀ (l h : ℕ) (hk : l + h ≤ J), l + h ≤ D.m →
    (h : ℝ) ≤ 2 * D.B (l + h) ^ (2 / 3 : ℝ) → ∀ y : X.Grp (l + h),
    let S := Finset.univ.filter (fun x => X.liftAncestor D.g l h x = y)
    let α := D.B (l + h) / D.B l
    eLpNorm (fun v =>
      let e : Amb n := v ⟨l + h, Nat.lt_succ_of_le hk⟩ y
      let P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec e e
      let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
        let u : Amb n := v ⟨l, by omega⟩ x
        Matrix.vecMulVec u u
      P * M * P - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P)
      (ENNReal.ofReal p) D.μ ≤
        ENNReal.ofReal (T * (1 + Real.log (D.B (l + h))) ^ 2 / D.B (l + h))
  chord : ∀ (l h : ℕ) (hk : l + h ≤ J), l + h ≤ D.m →
    (h : ℝ) ≤ 2 * D.B (l + h) ^ (2 / 3 : ℝ) → ∀ y : X.Grp l,
    eLpNorm (fun v => (v ⟨l, by omega⟩ y : Amb n) -
      v ⟨l + h, Nat.lt_succ_of_le hk⟩ (X.liftAncestor D.g l h y))
      (ENNReal.ofReal (4 * p)) D.μ ≤ ENNReal.ofReal (K * Real.sqrt (h / D.B (l + h)))

/-- The norm of an energy increment, in terms of the angular estimates and the
incoming coefficient moment. -/
theorem energy_step_from_angles [IsProbabilityMeasure D.μ]
    (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E)
    (p Cm Ct Cc Cs γ : ℝ) (hp : 1 ≤ p) (hCm : 0 ≤ Cm) (hCt : 0 ≤ Ct)
    (hCc : 0 ≤ Cc) (hCs : 0 ≤ Cs) (hγ : 0 ≤ γ)
    (hAngles : D.AngularBounds (2 * p) Ct Cc)
    (hspeed : ∀ (ι : Type) [Fintype ι] [Nonempty ι],
      ∀ (e : Sph n) (v : ι → Sph n) (α : ℝ), 1 / 2 ≤ α → α ≤ 1 →
      ∀ M : Matrix (Fin n) (Fin n) ℝ, M.transpose = -M →
        FormCalc.horizontalPart e M = M →
      |(Fintype.card ι : ℝ)⁻¹ * (∑ x, soNormSq (FormCalc.horizontalPart (v x) M) / α) -
        soNormSq M| ≤ soNormSq M * (Cs * directionError e v α))
    (i : ℕ) (hi : i + 1 < D.levels.length)
    (hb : 1 ≤ D.B (D.k i))
    (hratio : let l := D.k (i + 1)
      1 / 2 ≤ D.B (D.k i) / D.B l ∧ D.B (D.k i) / D.B l ≤ 1 ∧
        1 - D.B (D.k i) / D.B l ≤ 4 * γ * D.B (D.k i) ^ (-(1 / 3 : ℝ)))
    (hmom : costSpatialMoment D.μ (4 * p) D.Q (D.size E i) ≤ ENNReal.ofReal Cm) :
    eLpNorm (fun ω => D.energy E (i + 1) ω - D.energy E i ω) (ENNReal.ofReal p) D.μ ≤
      ENNReal.ofReal (Cm ^ 2 * (Cs * (49 * Ct + (4 * γ) ^ 2 + 4 * Cc ^ 4)) *
        D.B (D.k i) ^ (-(2 / 3 : ℝ))) := by
  let l := D.k (i + 1)
  let k := D.k i
  let h := k - l
  have hl : l = costNextLevel D.B k := (level_succ hi).1
  have hlk : l ≤ k := level_antitone (by omega) hi
  have heq : l + h = k := by dsimp [h]; omega
  have hk : k ≤ D.m := D.k_le (by omega : i < D.levels.length)
  have hkm : l + h ≤ D.m := heq.symm ▸ hk
  have hJ : l + h ≤ J := hkm.trans D.m_le
  have hdep := next_depth hb
  rw [← hl] at hdep
  have hshort : (h : ℝ) ≤ 2 * D.B (l + h) ^ (2 / 3 : ℝ) := by rw [heq]; exact hdep
  let Cang := 49 * Ct + (4 * γ) ^ 2 + 4 * Cc ^ 4
  have hα : 1 / 2 ≤ D.B (l + h) / D.B l := by rw [heq]; exact hratio.1
  have hα' : D.B (l + h) / D.B l ≤ 1 := by rw [heq]; exact hratio.2.1
  have hα'' : 1 - D.B (l + h) / D.B l ≤ 4 * γ * D.B (l + h) ^ (-(1 / 3 : ℝ)) := by
    rw [heq]
    exact hratio.2.2
  have herror := D.cellError_bound l h hJ (2 * p) Ct Cc γ (by linarith)
    hCt hCc hγ (heq.symm ▸ hb) hα' hα'' hshort
    (hAngles.tensor l h hJ hkm hshort) (hAngles.chord l h hJ hkm hshort)
  have herror' (x : X.Grp 0) :
      eLpNorm (fun ω => Cs * D.cellError l h hJ x ω) (ENNReal.ofReal (2 * p)) D.μ ≤
        ENNReal.ofReal (Cs * Cang * D.B k ^ (-(2 / 3 : ℝ))) := by
    change eLpNorm (Cs • D.cellError l h hJ x) _ D.μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hCs, mul_assoc, ENNReal.ofReal_mul hCs]
    gcongr
    simpa only [Cang, heq] using herror x
  have hpt := D.energy_step_pointwise E hE Cs hCs hspeed hi rfl heq hJ hα hα'
  have hres := D.energy_step_moment E p hp i hi Cm
    (Cs * Cang * D.B k ^ (-(2 / 3 : ℝ))) hCm
    (mul_nonneg (by dsimp [Cang]; positivity)
      (Real.rpow_nonneg (D.stiffness_pos k hk).le _))
    (fun x ω => Cs * D.cellError l h hJ x ω) hmom
    (fun x _ => (continuous_const.mul (D.cellError_continuous l h hJ x)).aestronglyMeasurable)
    (fun x _ => herror' x) hpt
  simpa only [Cang, k, mul_assoc] using hres

end SigmaModel.CostPathLength.HistoryPath
