module

public import SigmaModel.Statements.Step.Poly
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra


/-!
# First-order formal jets
The alignment and first-order tangent calculation used at L1949–L1953 and L1970.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

variable {X X' : Type}

theorem coeff_gramSum {ι : Type*} (F : ι → Gram X X') (m : Sym2 (Leg X X') →₀ ℕ) :
    MvPowerSeries.coeff m (gramSum F) = ∑' i, MvPowerSeries.coeff m (F i) := rfl

theorem coeff_formalSum {ι : Type*} (F : ι → Formal X X') (j : ℕ) :
    PowerSeries.coeff j (formalSum F) = gramSum (fun i => PowerSeries.coeff j (F i)) :=
  PowerSeries.coeff_mk _ _

theorem gramSum_zero {ι : Type*} :
    gramSum (fun _ : ι => (0 : Gram X X')) = 0 := by
  ext m
  simp [coeff_gramSum]

theorem gramSum_const {ι : Type*} (f : ι → ℝ) :
    gramSum (fun i => (MvPowerSeries.C (f i) : Gram X X')) = MvPowerSeries.C (∑' i, f i) := by
  ext m
  by_cases hm : m = 0 <;> simp [coeff_gramSum, MvPowerSeries.coeff_C, hm]

theorem coeff_mul_zero (F H : Formal X X') :
    PowerSeries.coeff 0 (F * H) = PowerSeries.coeff 0 F * PowerSeries.coeff 0 H := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

theorem coeff_mul_one (F H : Formal X X') :
    PowerSeries.coeff 1 (F * H) =
      PowerSeries.coeff 1 F * PowerSeries.coeff 0 H +
      PowerSeries.coeff 0 F * PowerSeries.coeff 1 H := by
  rw [PowerSeries.coeff_one_mul, PowerSeries.coeff_zero_eq_constantCoeff, mul_comm
    (PowerSeries.coeff 1 H)]

theorem coeff_kerVec_const {A B : Type} (K : A → B → ℝ)
    (U : B → FormalVec X X') (j : ℕ) (b : B → Leg X X' → ℝ)
    (hU : ∀ x a, PowerSeries.coeff j (U x a) = MvPowerSeries.C (b x a))
    (y : A) (a : Leg X X') :
    PowerSeries.coeff j (kerVec K U y a) = MvPowerSeries.C (∑' x, K y x * b x a) := by
  unfold kerVec
  rw [coeff_formalSum]
  have h (x : B) : PowerSeries.coeff j (K y x • U x a) =
      MvPowerSeries.C (K y x * b x a) := by
    rw [PowerSeries.coeff_smul, hU, Algebra.smul_def]
    change MvPowerSeries.C (K y x) * MvPowerSeries.C (b x a) = _
    rw [map_mul]
  simp only [h]
  exact gramSum_const _

theorem coeff_kerVec_zero {A B : Type} (K : A → B → ℝ)
    (U : B → FormalVec X X') (j : ℕ) (hU : ∀ x a, PowerSeries.coeff j (U x a) = 0)
    (y : A) (a : Leg X X') :
    PowerSeries.coeff j (kerVec K U y a) = 0 := by
  unfold kerVec
  simp only [coeff_formalSum, PowerSeries.coeff_smul, hU, smul_zero, gramSum_zero]

theorem legVec_zero (a b : Leg X X') :
    PowerSeries.coeff 0 (legVec a b) = if a = b then 1 else 0 := by
  unfold legVec
  by_cases h : a = b
  · subst b
    simp
  · simp [h]

theorem legVec_one (a b : Leg X X') :
    PowerSeries.coeff 1 (legVec a b) = 0 := by
  unfold legVec
  by_cases h : a = b
  · subst b
    simp [PowerSeries.coeff_one]
  · simp [Pi.single_eq_of_ne (Ne.symm h)]

theorem sqrt_zero {F : Formal X X'} (hF : PowerSeries.coeff 0 F = 0) :
    PowerSeries.coeff 0 (formalSqrt F) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at hF ⊢
  simp [formalSqrt, hF]

theorem sqrt_one {F : Formal X X'} (hF0 : PowerSeries.coeff 0 F = 0)
    (hF1 : PowerSeries.coeff 1 F = 0) : PowerSeries.coeff 1 (formalSqrt F) = 0 := by
  simp [formalSqrt, PowerSeries.coeff_one, hF0, hF1, coeff_mul_zero, coeff_mul_one,
    pow_succ]

theorem coeff_g_mul_zero (F : Formal X X') :
    PowerSeries.coeff 0 (formalG * F) = 0 := by
  simp [formalG, coeff_mul_zero]

theorem coeff_g_mul_one (F : Formal X X') :
    PowerSeries.coeff 1 (formalG * F) = PowerSeries.coeff 0 F := by
  simp [formalG]

theorem outSpin_zero (Y : X') (a : Leg X X') :
    PowerSeries.coeff 0 (outSpin Y a) = if a = .pole then 1 else 0 := by
  have h : PowerSeries.coeff 0
      (formalG^2 * PowerSeries.C (letter (.out Y : Leg X X') (.out Y))) = 0 := by
    simp [formalG, PowerSeries.coeff_X_pow]
  change PowerSeries.coeff 0
      (formalSqrt (formalG^2 * PowerSeries.C (letter (.out Y : Leg X X') (.out Y))) *
        legVec .pole a + formalG * legVec (.out Y) a) = _
  rw [map_add, coeff_mul_zero, sqrt_zero h, one_mul, coeff_g_mul_zero, add_zero, legVec_zero]
  by_cases ha : a = .pole <;> simp [ha, eq_comm]

theorem outSpin_one (Y : X') (a : Leg X X') :
    PowerSeries.coeff 1 (outSpin Y a) = if a = .out Y then 1 else 0 := by
  let F : Formal X X' := formalG^2 * PowerSeries.C (letter (.out Y : Leg X X') (.out Y))
  have h0 : PowerSeries.coeff 0 F = 0 := by
    simp [F, formalG, PowerSeries.coeff_X_pow]
  have h1 : PowerSeries.coeff 1 F = 0 := by
    simp [F, formalG, PowerSeries.coeff_X_pow]
  change PowerSeries.coeff 1
      (formalSqrt F * legVec .pole a + formalG * legVec (.out Y) a) = _
  rw [map_add, coeff_mul_one, sqrt_one h0 h1, legVec_one, sqrt_zero h0,
    zero_mul, mul_zero, add_zero, zero_add, coeff_g_mul_one, legVec_zero]
  by_cases ha : a = .out Y <;> simp [ha, eq_comm]

/-! ### Tangent first-order vectors and kernel products -/

def outerCoeff {A : Type} (K : A → X' → ℝ) (x : A) : Leg X X' → ℝ
  | .out Y => K x Y
  | _ => 0

theorem letter_pole_out (Y : X') : letter (.pole : Leg X X') (.out Y) = 0 := by
  simp [letter, letterPoly]

theorem dot_zero_right {U V : FormalVec X X'}
    (hV : ∀ a, PowerSeries.coeff 0 (V a) = 0) :
    PowerSeries.coeff 0 (formalDot U V) = 0 := by
  simp [formalDot, coeff_formalSum, coeff_mul_zero, hV, gramSum_zero]

theorem dot_one_right {U V : FormalVec X X'}
    (hU : ∀ a, PowerSeries.coeff 0 (U a) = if a = .pole then 1 else 0)
    (hV : ∀ a, PowerSeries.coeff 0 (V a) = 0)
    (hP : PowerSeries.coeff 1 (V .pole) = 0)
    (hN : ∀ x, PowerSeries.coeff 1 (V (.noise x)) = 0) :
    PowerSeries.coeff 1 (formalDot U V) = 0 := by
  unfold formalDot
  rw [coeff_formalSum]
  have h (p : Leg X X' × Leg X X') :
      PowerSeries.coeff 1 (U p.1 * V p.2 * PowerSeries.C (letter p.1 p.2)) = 0 := by
    rw [coeff_mul_one, coeff_mul_one, coeff_mul_zero, PowerSeries.coeff_C,
      PowerSeries.coeff_C]
    simp only [hU, hV, mul_zero, add_zero, zero_add, ite_true,
      Nat.one_ne_zero, ite_false]
    rcases p with ⟨a,b⟩
    by_cases ha : a = .pole
    · subst a
      cases b <;> simp [hP, hN, letter_pole_out]
    · simp [ha]
  simp only [h, gramSum_zero]

theorem tang_zero {T U : FormalVec X X'} (hU : ∀ a, PowerSeries.coeff 0 (U a) = 0)
    (a : Leg X X') : PowerSeries.coeff 0 (formalTang T U a) = 0 := by
  change PowerSeries.coeff 0 (U a - formalDot T U * T a) = 0
  rw [map_sub, coeff_mul_zero, hU, dot_zero_right hU, zero_mul, sub_zero]

theorem tang_one {T U : FormalVec X X'}
    (hT : ∀ a, PowerSeries.coeff 0 (T a) = if a = .pole then 1 else 0)
    (hU : ∀ a, PowerSeries.coeff 0 (U a) = 0)
    (hP : PowerSeries.coeff 1 (U .pole) = 0)
    (hN : ∀ x, PowerSeries.coeff 1 (U (.noise x)) = 0) (a : Leg X X') :
    PowerSeries.coeff 1 (formalTang T U a) = PowerSeries.coeff 1 (U a) := by
  change PowerSeries.coeff 1 (U a - formalDot T U * T a) = _
  rw [map_sub, coeff_mul_one, dot_zero_right hU, dot_one_right hT hU hP hN,
    zero_mul, zero_mul, zero_add, sub_zero]

theorem kerVec_outer {A B : Type} (K : A → B → ℝ) (J : B → X' → ℝ)
    (U : B → FormalVec X X') (j : ℕ)
    (hU : ∀ x a, PowerSeries.coeff j (U x a) = MvPowerSeries.C (outerCoeff J x a))
    (y : A) (a : Leg X X') :
    PowerSeries.coeff j (kerVec K U y a) = MvPowerSeries.C (outerCoeff (kerMul K J) y a) := by
  rw [coeff_kerVec_const K U j _ hU]
  cases a <;> simp [outerCoeff, kerMul]

theorem tang_outer {T U : FormalVec X X'} {A : Type} (K : A → X' → ℝ) (x : A)
    (hT : ∀ a, PowerSeries.coeff 0 (T a) = if a = .pole then 1 else 0)
    (hU : ∀ a, PowerSeries.coeff 0 (U a) = 0)
    (hU1 : ∀ a, PowerSeries.coeff 1 (U a) = MvPowerSeries.C (outerCoeff K x a))
    (a : Leg X X') :
    PowerSeries.coeff 1 (formalTang T U a) = MvPowerSeries.C (outerCoeff K x a) := by
  rw [tang_one hT hU (by simp [hU1, outerCoeff]) (fun y => by simp [hU1, outerCoeff])]
  exact hU1 a

end SigmaModel.FormalContraction



/-!
# First-order conditional mean
L1949–L1953. The two tangent projections fix the linearised affine displacement;
the normal equation then gives the negative of that displacement.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical ObsFold

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X']

theorem mean_jet (I : FormalInput X X') (K : X → X' → ℝ)
    (hFull : AbsBound I.full) (hCov : AbsBound I.ops.cov) (hK : AbsBound K)
    (hInv : kerMul I.ops.cov (kerMul (kerT I.full) I.full) = kerOne)
    (hOff0 : ∀ h a, PowerSeries.coeff 0 (I.offset h a) = 0)
    (hOff1 : ∀ h a, PowerSeries.coeff 1 (I.offset h a) =
      MvPowerSeries.C (outerCoeff (kerMul I.full K) h a)) :
    (∀ x a, PowerSeries.coeff 0 (I.mean x a) = 0) ∧
    (∀ x a, PowerSeries.coeff 1 (I.mean x a) =
      MvPowerSeries.C (outerCoeff (fun x Y => -K x Y) x a)) := by
  let J := kerMul (kerT I.full) (kerMul I.full K)
  let V := fun y => formalTang (I.ref y) (kerVec (kerT I.full) I.offset y)
  have hV0 (x : X) (a : Leg X X') : PowerSeries.coeff 0 (V x a) = 0 :=
    tang_zero (coeff_kerVec_zero _ _ 0 hOff0 x) a
  have hV1 (x : X) (a : Leg X X') :
      PowerSeries.coeff 1 (V x a) = MvPowerSeries.C (outerCoeff J x a) := by
    exact tang_outer J x (outSpin_zero (I.parent x))
      (coeff_kerVec_zero _ _ 0 hOff0 x)
      (kerVec_outer _ _ _ 1 hOff1 x) a
  constructor
  · intro x a
    change PowerSeries.coeff 0 (-(formalTang (I.ref x) (kerVec I.ops.cov V x) a)) = 0
    rw [map_neg, tang_zero (coeff_kerVec_zero _ _ 0 hV0 x), neg_zero]
  · have hEq : kerMul I.ops.cov J = K := by
      unfold J
      rw [← kerMul_assoc hFull.transpose hFull hK,
        ← kerMul_assoc hCov (hFull.transpose.mul hFull).2 hK, hInv, kerMul_one_left]
    intro x a
    change PowerSeries.coeff 1 (-(formalTang (I.ref x) (kerVec I.ops.cov V x) a)) = _
    have hRef (a : Leg X X') :
        PowerSeries.coeff 0 (I.ref x a) = if a = .pole then 1 else 0 :=
      outSpin_zero (I.parent x) a
    rw [map_neg, tang_outer (kerMul I.ops.cov J) x hRef
      (coeff_kerVec_zero _ _ 0 hV0 x) (kerVec_outer _ _ _ 1 hV1 x), hEq]
    cases a <;> simp [outerCoeff]

noncomputable def parentKernel (I : FormalInput X X') : X → X' → ℝ :=
  fun x Y => if I.parent x = Y then 1 else 0

omit [AddCommGroup X] [AddCommGroup X'] in
theorem outSpin_first (Y : X') (a : Leg X X') :
    PowerSeries.coeff 1 (outSpin Y a) = MvPowerSeries.C (outerCoeff kerOne Y a) := by
  rw [outSpin_one]
  cases a with
  | pole => simp [outerCoeff]
  | noise x => simp [outerCoeff]
  | out Z =>
    by_cases h : Y = Z <;> simp [outerCoeff, kerOne, h, eq_comm]

theorem ref_first (I : FormalInput X X') (x : X) (a : Leg X X') :
    PowerSeries.coeff 1 (I.ref x a) = MvPowerSeries.C (outerCoeff (parentKernel I) x a) :=
  outSpin_first (I.parent x) a

omit [AddCommGroup X] [AddCommGroup X'] in
theorem kerVec_pole {A B : Type} (K : A → B → ℝ) (U : B → FormalVec X X')
    (hK : ∀ x, HasSum (K x) 1)
    (hU : ∀ x a, PowerSeries.coeff 0 (U x a) = if a = .pole then 1 else 0)
    (y : A) (a : Leg X X') :
    PowerSeries.coeff 0 (kerVec K U y a) = if a = .pole then 1 else 0 := by
  have h (x : B) (a : Leg X X') :
      PowerSeries.coeff 0 (U x a) = MvPowerSeries.C (if a = .pole then (1 : ℝ) else 0) := by
    rw [hU]
    split_ifs <;> simp
  rw [coeff_kerVec_const K U 0 _ h]
  split_ifs <;> simp [HasSum.tsum_eq (hK y)]

theorem offset_jet (I : FormalInput X X')
    (hP : ∀ x, HasSum (I.ops.pred x) 1)
    (hQ : I.AvgOne)
    (hFine : ∀ r, I.offset (Sum.inl r) =
      kerVec I.rows (fun x => I.ref x - kerVec I.ops.pred outSpin x) r)
    (hCoarse : ∀ Y, I.offset (Sum.inr Y) =
      kerVec I.ops.avg (kerVec I.ops.pred outSpin) Y - outSpin Y)
    (hQK : kerMul I.ops.avg (fun x Y => parentKernel I x Y - I.ops.pred x Y) =
      fun Y Z => kerOne Y Z - kerMul I.ops.avg I.ops.pred Y Z) :
    (∀ h a, PowerSeries.coeff 0 (I.offset h a) = 0) ∧
    (∀ h a, PowerSeries.coeff 1 (I.offset h a) =
      MvPowerSeries.C (outerCoeff
        (kerMul I.full (fun x Y => parentKernel I x Y - I.ops.pred x Y)) h a)) := by
  let PV : X → FormalVec X X' := kerVec I.ops.pred outSpin
  let K := fun x Y => parentKernel I x Y - I.ops.pred x Y
  have hPV0 (x : X) (a : Leg X X') :
      PowerSeries.coeff 0 (PV x a) = if a = .pole then 1 else 0 :=
    kerVec_pole _ _ hP outSpin_zero x a
  have hPV1 (x : X) (a : Leg X X') :
      PowerSeries.coeff 1 (PV x a) = MvPowerSeries.C (outerCoeff I.ops.pred x a) := by
    unfold PV
    rw [kerVec_outer _ _ _ 1 outSpin_first, kerMul_one_right]
  have hD0 (x : X) (a : Leg X X') :
      PowerSeries.coeff 0 ((I.ref x - PV x) a) = 0 := by
    rw [Pi.sub_apply, map_sub, hPV0]
    change PowerSeries.coeff 0 (outSpin (I.parent x) a) - _ = _
    rw [outSpin_zero, sub_self]
  have hD1 (x : X) (a : Leg X X') :
      PowerSeries.coeff 1 ((I.ref x - PV x) a) = MvPowerSeries.C (outerCoeff K x a) := by
    rw [Pi.sub_apply, map_sub, hPV1, ref_first, ← map_sub]
    cases a <;> simp [outerCoeff, K]
  constructor
  · intro h a
    cases h with
    | inl r => rw [hFine]; exact coeff_kerVec_zero _ _ _ hD0 r a
    | inr Y =>
      rw [hCoarse, Pi.sub_apply, map_sub, kerVec_pole _ _ hQ hPV0, outSpin_zero, sub_self]
  · intro h a
    cases h with
    | inl r => rw [hFine]; exact kerVec_outer _ _ _ _ hD1 r a
    | inr Y =>
      rw [hCoarse, Pi.sub_apply, map_sub, kerVec_outer _ _ _ _ hPV1, outSpin_first, ← map_sub]
      cases a with
      | pole => simp [outerCoeff]
      | noise x => simp [outerCoeff]
      | out Z =>
        simp only [outerCoeff]
        congr 1
        have h : kerMul I.full K (Sum.inr Y) Z = -kerMul I.ops.avg K Y Z := by
          unfold kerMul FormalInput.full
          simp only [Sum.elim_inr, neg_mul, tsum_neg]
        rw [h, show kerMul I.ops.avg K = _ from hQK]
        ring

end SigmaModel.FormalContraction




/-!
# The first-order spin and relative displacement
L1949–L1953 and L1970. The graph-chart sample has the linearised prediction
plus the projection of the ambient noise onto the tangent plane.
-/

@[expose] public section

namespace SigmaModel.FormalContraction

open Classical

variable {X X' : Type}

theorem gramSum_single {ι : Type*} (F : ι → Gram X X') (i : ι)
    (hF : ∀ j, j ≠ i → F j = 0) : gramSum F = F i := by
  ext m
  rw [coeff_gramSum, tsum_eq_single i]
  intro j hj
  rw [hF j hj, map_zero]

theorem letter_pole_pole : (letter (X := X) (X' := X') .pole .pole) = 1 := by
  simp [letter, letterPoly]

theorem letter_out_pole (Y : X') : letter (.out Y : Leg X X') .pole = 0 := by
  simp [letter, letterPoly]

theorem letter_noise_pole (x : X) :
    letter (.noise x : Leg X X') .pole = letter .pole (.noise x) := by
  simp only [letter, letterPoly, Sym2.eq_swap]

theorem dot_zero_pole_basis (T : FormalVec X X') (b : Leg X X')
    (hT : ∀ a, PowerSeries.coeff 0 (T a) = if a = .pole then 1 else 0) :
    PowerSeries.coeff 0 (formalDot T (legVec b)) = letter .pole b := by
  unfold formalDot
  simp only [coeff_formalSum, coeff_mul_zero, PowerSeries.coeff_C, ite_true, hT, legVec_zero]
  rw [gramSum_single _ ((.pole : Leg X X'), b)]
  · simp
  · rintro ⟨p,q⟩ h
    have hh : p ≠ .pole ∨ b ≠ q := by
      by_contra hn
      push Not at hn
      exact h (Prod.ext hn.1 hn.2.symm)
    rcases hh with hp | hq
    · simp [hp]
    · simp [hq]

theorem dot_zero_pole (U V : FormalVec X X')
    (hU : ∀ a, PowerSeries.coeff 0 (U a) = if a = .pole then 1 else 0)
    (hV : ∀ a, PowerSeries.coeff 0 (V a) = if a = .pole then 1 else 0) :
    PowerSeries.coeff 0 (formalDot U V) = 1 := by
  unfold formalDot
  simp only [coeff_formalSum, coeff_mul_zero, PowerSeries.coeff_C, ite_true, hU, hV]
  rw [gramSum_single _ ((.pole : Leg X X'), .pole)]
  · simp [letter_pole_pole]
  · rintro ⟨p,q⟩ h
    have hh : p ≠ .pole ∨ q ≠ .pole := by
      by_contra hn
      push Not at hn
      exact h (Prod.ext hn.1 hn.2)
    rcases hh with hp | hq
    · simp [hp]
    · simp [hq]

theorem dot_one_zero (U V : FormalVec X X')
    (hU : ∀ a, PowerSeries.coeff 0 (U a) = 0)
    (hV : ∀ a, PowerSeries.coeff 0 (V a) = 0) :
    PowerSeries.coeff 1 (formalDot U V) = 0 := by
  simp [formalDot, coeff_formalSum, coeff_mul_one, hU, hV, gramSum_zero]

/-- The coefficient of the tangent projection of one noise vector. -/
noncomputable def projectedNoise (x : X) : Leg X X' → Gram X X'
  | .pole => -letter .pole (.noise x)
  | .noise y => if y = x then 1 else 0
  | .out _ => 0

theorem tang_noise_zero (T : FormalVec X X') (x : X)
    (hT : ∀ a, PowerSeries.coeff 0 (T a) = if a = .pole then 1 else 0) (a : Leg X X') :
    PowerSeries.coeff 0 (formalTang T (legVec (.noise x)) a) = projectedNoise x a := by
  change PowerSeries.coeff 0 (legVec (.noise x) a - formalDot T (legVec (.noise x)) * T a) = _
  rw [map_sub, legVec_zero, coeff_mul_zero, dot_zero_pole_basis T _ hT, hT]
  cases a with
  | pole => simp [projectedNoise]
  | out Y => simp [projectedNoise]
  | noise y =>
    by_cases h : y = x
    · subst y; simp [projectedNoise]
    · simp [projectedNoise, h, Ne.symm h]

variable [AddCommGroup X] [AddCommGroup X']

/-- The first spin coefficient when the incoming affine equation has been solved. -/
noncomputable def spinFirst (I : FormalInput X X') (x : X) (a : Leg X X') : Gram X X' :=
  MvPowerSeries.C (outerCoeff I.ops.pred x a) + projectedNoise x a

theorem fineSpin_jet (I : FormalInput X X')
    (hMean0 : ∀ x a, PowerSeries.coeff 0 (I.mean x a) = 0)
    (hMean1 : ∀ x a, PowerSeries.coeff 1 (I.mean x a) =
      MvPowerSeries.C (outerCoeff (fun x Y => I.ops.pred x Y - parentKernel I x Y) x a)) :
    (∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0) ∧
    (∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a) := by
  have hChart0 (x : X) (a : Leg X X') : PowerSeries.coeff 0 (I.chart x a) = 0 := by
    change PowerSeries.coeff 0
      (I.mean x a + formalG * formalTang (I.ref x) (legVec (.noise x)) a) = _
    rw [map_add, hMean0, coeff_g_mul_zero, add_zero]
  have hChart1 (x : X) (a : Leg X X') : PowerSeries.coeff 1 (I.chart x a) =
      MvPowerSeries.C (outerCoeff (fun x Y => I.ops.pred x Y - parentKernel I x Y) x a) +
        projectedNoise x a := by
    change PowerSeries.coeff 1
      (I.mean x a + formalG * formalTang (I.ref x) (legVec (.noise x)) a) = _
    rw [map_add, hMean1, coeff_g_mul_one, tang_noise_zero (I.ref x) x (outSpin_zero (I.parent x))]
  have hDot0 (x : X) : PowerSeries.coeff 0 (formalDot (I.chart x) (I.chart x)) = 0 :=
    dot_zero_right (hChart0 x)
  have hDot1 (x : X) : PowerSeries.coeff 1 (formalDot (I.chart x) (I.chart x)) = 0 :=
    dot_one_zero _ _ (hChart0 x) (hChart0 x)
  constructor
  · intro x a
    change PowerSeries.coeff 0
      (formalSqrt (formalDot (I.chart x) (I.chart x)) * I.ref x a + I.chart x a) = _
    rw [map_add, coeff_mul_zero, sqrt_zero (hDot0 x), hChart0, one_mul, add_zero]
    exact outSpin_zero (I.parent x) a
  · intro x a
    change PowerSeries.coeff 1
      (formalSqrt (formalDot (I.chart x) (I.chart x)) * I.ref x a + I.chart x a) = _
    rw [map_add, coeff_mul_one, sqrt_one (hDot0 x) (hDot1 x),
      sqrt_zero (hDot0 x), zero_mul, one_mul, zero_add, ref_first, hChart1]
    unfold spinFirst
    cases a <;> simp [outerCoeff, map_sub]
    ring

omit [AddCommGroup X] [AddCommGroup X'] in
theorem gramSum_finset {ι : Type*} (F : ι → Gram X X') (S : Finset ι)
    (hF : ∀ i ∉ S, F i = 0) : gramSum F = ∑ i ∈ S, F i := by
  ext m
  rw [coeff_gramSum, map_sum, tsum_eq_sum]
  intro i hi
  rw [hF i hi, map_zero]

theorem dot_one_spin (I : FormalInput X X') (x y : X)
    (U V : FormalVec X X')
    (hU0 : ∀ a, PowerSeries.coeff 0 (U a) = if a = .pole then 1 else 0)
    (hV0 : ∀ a, PowerSeries.coeff 0 (V a) = if a = .pole then 1 else 0)
    (hU1 : ∀ a, PowerSeries.coeff 1 (U a) = spinFirst I x a)
    (hV1 : ∀ a, PowerSeries.coeff 1 (V a) = spinFirst I y a) :
    PowerSeries.coeff 1 (formalDot U V) = 0 := by
  let S : Finset (Leg X X' × Leg X X') :=
    {(.pole,.pole), (.noise x,.pole), (.pole,.noise y)}
  unfold formalDot
  simp only [coeff_formalSum, coeff_mul_one, coeff_mul_zero, PowerSeries.coeff_C, ite_true,
    Nat.one_ne_zero, ite_false, mul_zero, add_zero, hU0, hV0, hU1, hV1]
  rw [gramSum_finset _ S]
  · simp [S, spinFirst, outerCoeff, projectedNoise, letter_pole_pole, letter_noise_pole]
    ring
  · rintro ⟨a,b⟩ hab
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hab
    cases a <;> cases b <;>
      simp_all [spinFirst, outerCoeff, projectedNoise, letter_pole_out, letter_out_pole]

theorem relative_jet (I : FormalInput X X')
    (hSpin0 : ∀ x a, PowerSeries.coeff 0 (I.fineSpin x a) = if a = .pole then 1 else 0)
    (hSpin1 : ∀ x a, PowerSeries.coeff 1 (I.fineSpin x a) = spinFirst I x a)
    (o : X) (r : Site 0 0) (a : Leg X X') :
    PowerSeries.coeff 0 (I.relative o r a) = 0 ∧
    PowerSeries.coeff 1 (I.relative o r a) =
      spinFirst I (o + I.fine.proj (toLattice r)) a - spinFirst I o a := by
  let x := o + I.fine.proj (toLattice r)
  have h0 := dot_zero_pole (I.fineSpin o) (I.fineSpin x) (hSpin0 o) (hSpin0 x)
  have h1 := dot_one_spin I o x (I.fineSpin o) (I.fineSpin x)
    (hSpin0 o) (hSpin0 x) (hSpin1 o) (hSpin1 x)
  constructor
  · change PowerSeries.coeff 0
      (I.fineSpin x a - formalDot (I.fineSpin o) (I.fineSpin x) * I.fineSpin o a) = _
    rw [map_sub, coeff_mul_zero, h0, one_mul, hSpin0, hSpin0, sub_self]
  · change PowerSeries.coeff 1
      (I.fineSpin x a - formalDot (I.fineSpin o) (I.fineSpin x) * I.fineSpin o a) = _
    rw [map_sub, coeff_mul_one, h0, h1, zero_mul, one_mul, zero_add, hSpin1, hSpin1]

end SigmaModel.FormalContraction


