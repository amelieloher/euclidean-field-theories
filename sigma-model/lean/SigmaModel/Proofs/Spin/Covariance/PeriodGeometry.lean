module

public import SigmaModel.Proofs.Spin.Covariance.PeriodLeading
public import SigmaModel.Proofs.Spin.SameAncestor.RowCalculus

/-! L3668. The rectangular tower uses the same period group at both
resolutions, with the appropriate period vector at each level. -/

public section

namespace SigmaModel.SpinCovarianceProof

open ObsTorus ObsFold MobRadialTranslation
open scoped Matrix

/-- The rectangular period vector for an integer pair. -/
@[expose] def rectangleShift (t w : ℕ) : Lattice →+ Lattice where
  toFun z := ![(t:ℤ)*z 0,(w:ℤ)*z 1]
  map_zero' := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> simp [mul_add]

theorem rectangleShift_range (t w : ℕ) (z : Lattice) :
    (Periods.square t w).proj z = 0 ↔ z ∈ Set.range (rectangleShift t w) := by
  change ((z 0 : ZMod t),(z 1 : ZMod w)) = 0 ↔ _
  rw [Prod.ext_iff]
  change ((z 0 : ZMod t) = 0 ∧ (z 1 : ZMod w) = 0) ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨![a,b],?_⟩
    funext j
    fin_cases j
    · exact ha.symm
    · exact hb.symm
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a 0,rfl⟩,⟨a 1,rfl⟩⟩

theorem rectangleShift_injective (t w : ℕ) [NeZero t] [NeZero w] :
    Function.Injective (rectangleShift t w) := by
  intro a b h
  funext j
  fin_cases j
  · exact mul_left_cancel₀ (by exact_mod_cast (NeZero.ne t))
      (congrFun h 0)
  · exact mul_left_cancel₀ (by exact_mod_cast (NeZero.ne w))
      (congrFun h 1)

/-- Two period quotients with a shared integer period group. -/
@[expose] def rectangleQuotient (t w : ℕ) [NeZero t] [NeZero w] :
    PeriodQuotient Lattice Lattice (Site t w) :=
  PeriodQuotient.sites (Periods.square t w) (rectangleShift t w)
    (rectangleShift_range t w) (rectangleShift_injective t w)

theorem rectangleShift_up (φ : ℝ → ℝ) (L t w j i : ℕ) (hi : i ≤ j) (z : Lattice) :
    rectangleShift (towerSide L t j 0) (towerSide L w j 0) z =
      up (fun _ => ordinaryGrid φ L) 0 i
        (rectangleShift (towerSide L t j i) (towerSide L w j i) z) := by
  rw [up_ordinary]
  have he : j = i+(j-i) := by omega
  funext k
  fin_cases k <;> simp [rectangleShift,towerSide,Pi.smul_apply]
  all_goals
    rw [show (L:ℤ)^j = (L:ℤ)^i*(L:ℤ)^(j-i) by rw [← pow_add,← he]]
    ring

/-- Periodic covariance is the mixed bilinear form of the two periodized
prediction rows, at the actual depth. -/
theorem rectangle_covariance_bilinear (φ : ℝ → ℝ) (L t w j i : ℕ)
    [NeZero L] [NeZero t] [NeZero w] (hi : i ≤ j)
    (C : ℕ → Lattice → Lattice → ℝ)
    (hC : ∀ k Z x y, C k (x+(ordinaryGrid φ L).mat *ᵥ Z)
      (y+(ordinaryGrid φ L).mat *ᵥ Z) = C k x y)
    (hR : AbsBound (predChain (fun _ => ordinaryGrid φ L) C 0 i))
    (hCi : AbsBound (C i))
    (hper : ∀ z x y, C i (x+rectangleShift (towerSide L t j i) (towerSide L w j i) z)
      (y+rectangleShift (towerSide L t j i) (towerSide L w j i) z) = C i x y)
    (x y : Lattice) :
    let X := rectChain (towerSide L t j) (towerSide L w j)
    let P := predChain (fun _ => ordinaryGrid φ L) C 0 i
    spinPeriodCov (X.per 0) (fun _ => ordinaryGrid φ L) C i x y =
      ∑ u : X.Grp i, ∑ v : X.Grp i,
        (∑' z : {z // (X.per i).proj z = u}, P x z.1) *
        (foldKernel (X.per i).lift (X.per i).proj (C i) u v) *
        (∑' z : {z // (X.per i).proj z = v}, P y z.1) := by
  intro X P
  let T := rectangleQuotient (towerSide L t j 0) (towerSide L w j 0)
  let Q := rectangleQuotient (towerSide L t j i) (towerSide L w j i)
  have hPi : T.Invariant Q P := by
    intro z x y
    change P (rectangleShift _ _ z+x) (rectangleShift _ _ z+y) = _
    rw [add_comm _ x,add_comm _ y,rectangleShift_up φ L t w j i hi z]
    exact predChain_up hC 0 i x _ y
  have hQi : Q.Invariant Q (C i) := by
    intro z x y
    change C i (rectangleShift _ _ z+x) (rectangleShift _ _ z+y) = _
    simpa only [add_comm] using hper z x y
  have h := period_bilinear_form T Q P (C i) hR hCi hPi hQi (T.proj x) (T.proj y)
  rw [show spinPeriodCov (X.per 0) (fun _ => ordinaryGrid φ L) C i x y =
    T.fold T (kerMul (kerMul P (C i)) (kerT P)) (T.proj x) (T.proj y) from rfl,h]
  simp_rw [period_fold_representative T Q P hPi]
  rfl

end SigmaModel.SpinCovarianceProof
