module

public import SigmaModel.Proofs.Step.FormalBounds.ParameterCurve

/-!
# Polynomial dependence of the truncated formal algebra (L1914–L1926, L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

variable {X X' : Type}

theorem gramCurve_const (F : Gram X X') (D : ℕ) : GramCurve D (fun _ => F) :=
  fun m => curve_const (MvPowerSeries.coeff m F) D

theorem gramCurve_mono {D E : ℕ} {F : ℝ → Gram X X'} (h : GramCurve D F) (hle : D ≤ E) :
    GramCurve E F := fun m => curve_mono (h m) hle

theorem gramCurve_add {D : ℕ} {F H : ℝ → Gram X X'}
    (hF : GramCurve D F) (hH : GramCurve D H) : GramCurve D (fun t => F t + H t) := by
  intro m
  simp only [map_add]
  exact curve_add (hF m) (hH m)

theorem gramCurve_sub {D : ℕ} {F H : ℝ → Gram X X'}
    (hF : GramCurve D F) (hH : GramCurve D H) : GramCurve D (fun t => F t - H t) := by
  intro m
  simp only [map_sub]
  exact curve_sub (hF m) (hH m)

theorem gramCurve_neg {D : ℕ} {F : ℝ → Gram X X'} (hF : GramCurve D F) :
    GramCurve D (fun t => -F t) := by
  intro m
  simp only [map_neg]
  exact curve_neg (hF m)

theorem gramCurve_mul {D E : ℕ} {F H : ℝ → Gram X X'}
    (hF : GramCurve D F) (hH : GramCurve E H) : GramCurve (D + E) (fun t => F t * H t) := by
  classical
  intro m
  simp only [MvPowerSeries.coeff_mul]
  exact curve_sum _ (fun p _ => curve_mul (hF p.1) (hH p.2))

theorem gramCurve_smul {D E : ℕ} {F : ℝ → Gram X X'} {a : ℝ → ℝ}
    (ha : ParameterCurve D a) (hF : GramCurve E F) :
    GramCurve (D + E) (fun t => a t • F t) := by
  intro m
  simp only [MvPowerSeries.coeff_smul]
  exact curve_mul ha (hF m)

theorem gramCurve_sum {ι : Type*} {D : ℕ} {F : ℝ → ι → Gram X X'} (S : Finset ι)
    (hF : ∀ i ∈ S, GramCurve D (fun t => F t i)) :
    GramCurve D (fun t => ∑ i ∈ S, F t i) := by
  intro m
  simp only [map_sum]
  exact curve_sum S fun i hi => hF i hi m

theorem gramCurve_gramSum {ι : Type*} {D : ℕ} {F : ℝ → ι → Gram X X'}
    (hF : ∀ i, GramCurve D (fun t => F t i))
    (hs : ∀ t, Gram.SummableFamily (F t)) : GramCurve D (fun t => gramSum (F t)) := by
  intro m
  change ParameterCurve D (fun t => ∑' i, MvPowerSeries.coeff m (F t i))
  apply curve_tsum (fun i => hF i m)
  intro j _
  exact Summable.of_norm (by simpa only [Real.norm_eq_abs] using hs j m)

/-- Every retained coefficient depends polynomially on the parameter. -/
@[expose] def FormalCurve (D : ℕ) (F : ℝ → Formal X X') : Prop :=
  ∀ j ≤ 7, GramCurve D (fun t => PowerSeries.coeff j (F t))

theorem formalCurve_mono {D E : ℕ} {F : ℝ → Formal X X'} (h : FormalCurve D F)
    (hle : D ≤ E) : FormalCurve E F := fun j hj => gramCurve_mono (h j hj) hle

theorem formalCurve_const (F : Formal X X') (D : ℕ) : FormalCurve D (fun _ => F) :=
  fun j _ => gramCurve_const (PowerSeries.coeff j F) D

theorem formalCurve_add {D : ℕ} {F H : ℝ → Formal X X'}
    (hF : FormalCurve D F) (hH : FormalCurve D H) :
    FormalCurve D (fun t => F t + H t) := by
  intro j hj
  simp only [map_add]
  exact gramCurve_add (hF j hj) (hH j hj)

theorem formalCurve_sub {D : ℕ} {F H : ℝ → Formal X X'}
    (hF : FormalCurve D F) (hH : FormalCurve D H) :
    FormalCurve D (fun t => F t - H t) := by
  intro j hj
  simp only [map_sub]
  exact gramCurve_sub (hF j hj) (hH j hj)

theorem formalCurve_neg {D : ℕ} {F : ℝ → Formal X X'} (hF : FormalCurve D F) :
    FormalCurve D (fun t => -F t) := by
  intro j hj
  simp only [map_neg]
  exact gramCurve_neg (hF j hj)

theorem formalCurve_mul {D E : ℕ} {F H : ℝ → Formal X X'}
    (hF : FormalCurve D F) (hH : FormalCurve E H) :
    FormalCurve (D + E) (fun t => F t * H t) := by
  intro j hj
  simp only [PowerSeries.coeff_mul]
  apply gramCurve_sum
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  exact gramCurve_mul (hF p.1 (by omega)) (hH p.2 (by omega))

theorem formalCurve_smul {D E : ℕ} {F : ℝ → Formal X X'} {a : ℝ → ℝ}
    (ha : ParameterCurve D a) (hF : FormalCurve E F) :
    FormalCurve (D + E) (fun t => a t • F t) := by
  intro j hj
  simp only [PowerSeries.coeff_smul]
  exact gramCurve_smul ha (hF j hj)

theorem formalCurve_sum {ι : Type*} {D : ℕ} {F : ℝ → ι → Formal X X'} (S : Finset ι)
    (hF : ∀ i ∈ S, FormalCurve D (fun t => F t i)) :
    FormalCurve D (fun t => ∑ i ∈ S, F t i) := by
  intro j hj
  simp only [map_sum]
  exact gramCurve_sum S fun i hi => hF i hi j hj

theorem formalCurve_formalSum {ι : Type*} {D : ℕ} {F : ℝ → ι → Formal X X'}
    (hF : ∀ i, FormalCurve D (fun t => F t i))
    (hs : ∀ t, Formal.SummableThrough 7 (F t)) :
    FormalCurve D (fun t => formalSum (F t)) := by
  intro j hj
  simp only [formalSum, PowerSeries.coeff_mk]
  exact gramCurve_gramSum (fun i => hF i j hj) (fun t => hs t j hj)

/-- The indicated degree bound is shared by the indexed family. -/
@[expose] def ScalarCurve {ι : Type*} (D : ℕ) (F : ℝ → ι → Formal X X') : Prop :=
  ∀ i, FormalCurve D (fun t => F t i)

/-- The indicated degree bound also applies to every free vector component. -/
@[expose] def VectorCurve {ι : Type*} (D : ℕ) (U : ℝ → ι → FormalVec X X') : Prop :=
  ∀ i l, FormalCurve D (fun t => U t i l)

@[expose] def KernelCurve {ι κ : Type*} (D : ℕ) (A : ℝ → ι → κ → ℝ) : Prop :=
  ∀ i k, ParameterCurve D (fun t => A t i k)

theorem scalarCurve_const {ι : Type*} (F : ι → Formal X X') :
    ScalarCurve 0 (fun _ => F) := fun i => formalCurve_const (F i) 0

theorem vectorCurve_const {ι : Type*} (U : ι → FormalVec X X') :
    VectorCurve 0 (fun _ => U) := fun i l => formalCurve_const (U i l) 0

theorem scalarCurve_mono {ι : Type*} {D E : ℕ} {F : ℝ → ι → Formal X X'}
    (hF : ScalarCurve D F) (h : D ≤ E) : ScalarCurve E F :=
  fun i => formalCurve_mono (hF i) h

theorem vectorCurve_mono {ι : Type*} {D E : ℕ} {U : ℝ → ι → FormalVec X X'}
    (hU : VectorCurve D U) (h : D ≤ E) : VectorCurve E U :=
  fun i l => formalCurve_mono (hU i l) h

theorem vectorCurve_reindex {ι κ : Type*} {D : ℕ} {U : ℝ → ι → FormalVec X X'}
    (hU : VectorCurve D U) (f : κ → ι) : VectorCurve D (fun t k => U t (f k)) :=
  fun k => hU (f k)

theorem scalarCurve_add {ι : Type*} {D E : ℕ} {F H : ℝ → ι → Formal X X'}
    (hF : ScalarCurve D F) (hH : ScalarCurve E H) :
    ScalarCurve (max D E) (fun t i => F t i + H t i) :=
  fun i => formalCurve_add (formalCurve_mono (hF i) (le_max_left _ _))
    (formalCurve_mono (hH i) (le_max_right _ _))

theorem scalarCurve_sub {ι : Type*} {D E : ℕ} {F H : ℝ → ι → Formal X X'}
    (hF : ScalarCurve D F) (hH : ScalarCurve E H) :
    ScalarCurve (max D E) (fun t i => F t i - H t i) :=
  fun i => formalCurve_sub (formalCurve_mono (hF i) (le_max_left _ _))
    (formalCurve_mono (hH i) (le_max_right _ _))

theorem scalarCurve_mul {ι : Type*} {D E : ℕ} {F H : ℝ → ι → Formal X X'}
    (hF : ScalarCurve D F) (hH : ScalarCurve E H) :
    ScalarCurve (D + E) (fun t i => F t i * H t i) :=
  fun i => formalCurve_mul (hF i) (hH i)

theorem scalarCurve_smul {ι : Type*} {F : ℝ → ι → Formal X X'} {a : ℝ → ι → ℝ} {D E : ℕ}
    (ha : ∀ i, ParameterCurve D (fun t => a t i)) (hF : ScalarCurve E F) :
    ScalarCurve (D + E) (fun t i => a t i • F t i) :=
  fun i => formalCurve_smul (ha i) (hF i)

theorem scalarCurve_real_smul {ι : Type*} {D : ℕ} {F : ℝ → ι → Formal X X'} (hF : ScalarCurve D F)
    (a : ι → ℝ) : ScalarCurve D (fun t i => a i • F t i) := by
  simpa only [Nat.zero_add] using scalarCurve_smul (fun i => curve_const (a i) 0) hF

theorem scalarCurve_pow {ι : Type*} {D : ℕ} {F : ℝ → ι → Formal X X'} (hF : ScalarCurve D F)
    (k : ℕ) : ScalarCurve (D * k) (fun t i => F t i ^ k) := by
  induction k with
  | zero => simpa only [pow_zero, Nat.mul_zero] using
      scalarCurve_const (fun _ : ι => (1 : Formal X X'))
  | succ k ih => simpa only [pow_succ, Nat.mul_succ] using scalarCurve_mul ih hF

theorem scalarCurve_sqrt {ι : Type*} {D : ℕ} {F : ℝ → ι → Formal X X'} (hF : ScalarCurve D F) :
    ScalarCurve (3 * D) (fun t i => formalSqrt (F t i)) := by
  apply scalarCurve_mono (scalarCurve_sub (scalarCurve_sub
    (scalarCurve_sub (scalarCurve_const (fun _ => 1))
    (scalarCurve_real_smul hF (fun _ => 1 / 2)))
    (scalarCurve_real_smul (scalarCurve_pow hF 2) (fun _ => 1 / 8)))
    (scalarCurve_real_smul (scalarCurve_pow hF 3) (fun _ => 1 / 16)))
  omega

theorem scalarCurve_invSqrt {ι : Type*} {D : ℕ} {F : ℝ → ι → Formal X X'} (hF : ScalarCurve D F) :
    ScalarCurve (3 * D) (fun t i => formalInvSqrt (F t i)) := by
  apply scalarCurve_mono (scalarCurve_add (scalarCurve_add
    (scalarCurve_add (scalarCurve_const (fun _ => 1))
    (scalarCurve_real_smul hF (fun _ => 1 / 2)))
    (scalarCurve_real_smul (scalarCurve_pow hF 2) (fun _ => 3 / 8)))
    (scalarCurve_real_smul (scalarCurve_pow hF 3) (fun _ => 5 / 16)))
  omega

theorem scalarCurve_halfLog {ι : Type*} {D : ℕ} {F : ℝ → ι → Formal X X'} (hF : ScalarCurve D F) :
    ScalarCurve (3 * D) (fun t i => formalHalfLog (F t i)) := by
  apply scalarCurve_mono (scalarCurve_add (scalarCurve_add
    (scalarCurve_real_smul hF (fun _ => 1 / 2))
    (scalarCurve_real_smul (scalarCurve_pow hF 2) (fun _ => 1 / 4)))
    (scalarCurve_real_smul (scalarCurve_pow hF 3) (fun _ => 1 / 6)))
  omega

theorem scalarCurve_finite_prod {ι κ : Type*} {D : ℕ} {F : ℝ → ι → κ → Formal X X'} (S : Finset κ)
    (hF : ∀ k ∈ S, ScalarCurve D (fun t i => F t i k)) :
    ScalarCurve (D * S.card) (fun t i => ∏ k ∈ S, F t i k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.card_empty, Nat.mul_zero] using
      scalarCurve_const (fun _ : ι => (1 : Formal X X'))
  | insert k S hk ih =>
    simp only [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.mul_succ]
    have h := scalarCurve_mul (hF k (Finset.mem_insert_self _ _))
      (ih fun l hl => hF l (Finset.mem_insert_of_mem hl))
    rwa [Nat.add_comm] at h

theorem vectorCurve_add {ι : Type*} {D E : ℕ} {U V : ℝ → ι → FormalVec X X'}
    (hU : VectorCurve D U) (hV : VectorCurve E V) :
    VectorCurve (max D E) (fun t i => U t i + V t i) :=
  fun i l => formalCurve_add (formalCurve_mono (hU i l) (le_max_left _ _))
    (formalCurve_mono (hV i l) (le_max_right _ _))

theorem vectorCurve_sub {ι : Type*} {D E : ℕ} {U V : ℝ → ι → FormalVec X X'}
    (hU : VectorCurve D U) (hV : VectorCurve E V) :
    VectorCurve (max D E) (fun t i => U t i - V t i) :=
  fun i l => formalCurve_sub (formalCurve_mono (hU i l) (le_max_left _ _))
    (formalCurve_mono (hV i l) (le_max_right _ _))

theorem vectorCurve_neg {ι : Type*} {D : ℕ} {U : ℝ → ι → FormalVec X X'} (hU : VectorCurve D U) :
    VectorCurve D (fun t i => -U t i) := fun i l => formalCurve_neg (hU i l)

theorem vectorCurve_smul {ι : Type*} {D E : ℕ} {F : ℝ → ι → Formal X X'}
    {U : ℝ → ι → FormalVec X X'}
    (hF : ScalarCurve D F) (hU : VectorCurve E U) :
    VectorCurve (D + E) (fun t i => F t i • U t i) :=
  fun i l => formalCurve_mul (hF i) (hU i l)

theorem vectorCurve_join {ι κ : Type*} {D E : ℕ}
    {U : ℝ → ι → FormalVec X X'} {V : ℝ → κ → FormalVec X X'}
    (hU : VectorCurve D U) (hV : VectorCurve E V) :
    VectorCurve (max D E) (fun t => Sum.elim (U t) (V t)) := by
  intro i l
  cases i with
  | inl i => exact formalCurve_mono (hU i l) (le_max_left _ _)
  | inr i => exact formalCurve_mono (hV i l) (le_max_right _ _)

theorem kernelCurve_transpose {ι κ : Type*} {D : ℕ} {A : ℝ → ι → κ → ℝ} (hA : KernelCurve D A) :
    KernelCurve D (fun t k i => A t i k) := fun k i => hA i k

theorem vectorCurve_kernel {ι κ : Type*} {D E : ℕ} {A : ℝ → ι → κ → ℝ} {U : ℝ → κ → FormalVec X X'}
    (hA : KernelCurve D A) (hU : VectorCurve E U) (hs : ∀ t, FormalVec.HasKernelSums (A t) (U t)) :
    VectorCurve (D + E) (fun t => kerVec (A t) (U t)) :=
  fun i l => formalCurve_formalSum (fun k => formalCurve_smul (hA i k) (hU k l))
    (fun t => hs t i l)

private theorem letter_coeff_relevant (m : Monomial X X') (a b : Leg X X')
    (h : MvPowerSeries.coeff m (letter a b) ≠ 0) :
    (a = .pole ∧ b = .pole) ∨ m = Finsupp.single s(a, b) 1 := by
  classical
  cases a <;> cases b <;>
    simp only [letter, letterPoly, MvPolynomial.coe_X, MvPolynomial.coe_one,
      MvPolynomial.coe_zero, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one, map_zero] at h <;>
    simp_all

private noncomputable def dotLegs (m : Monomial X X') : Finset (Leg X X') := by
  classical
  exact insert .pole (m.support.biUnion fun s => {s.out.1, s.out.2})

private theorem mem_dotLegs {m : Monomial X X'} {a : Leg X X'} {s : Sym2 (Leg X X')}
    (hs : s ∈ m.support) (ha : a ∈ s) : a ∈ dotLegs m := by
  classical
  unfold dotLegs
  apply Finset.mem_insert_of_mem
  apply Finset.mem_biUnion.mpr
  refine ⟨s, hs, ?_⟩
  have he : s(s.out.1, s.out.2) = s := Quot.out_eq s
  rw [← he] at ha
  simpa only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff] using ha

private theorem dot_term_vanish {U V : FormalVec X X'} {j : ℕ}
    {m : Monomial X X'} {p : Leg X X' × Leg X X'}
    (hp : p ∉ dotLegs m ×ˢ dotLegs m) :
    MvPowerSeries.coeff m (PowerSeries.coeff j
      (U p.1 * V p.2 * PowerSeries.C (letter p.1 p.2))) = 0 := by
  classical
  rw [PowerSeries.coeff_mul_C, MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  suffices hz : MvPowerSeries.coeff q.2 (letter p.1 p.2) = 0 by rw [hz, mul_zero]
  by_contra hn
  apply hp
  have h : q.2 ≤ m := by
    rw [← Finset.mem_antidiagonal.mp hq]
    exact le_add_of_nonneg_left (by exact zero_le)
  rcases letter_coeff_relevant q.2 p.1 p.2 hn with he | he
  · simp [dotLegs, he.1, he.2]
  · have hs : s(p.1, p.2) ∈ m.support := by
      rw [Finsupp.mem_support_iff]
      have h' := h s(p.1, p.2)
      rw [he, Finsupp.single_eq_same] at h'
      omega
    exact Finset.mem_product.mpr ⟨mem_dotLegs hs (Sym2.mem_mk_left _ _),
      mem_dotLegs hs (Sym2.mem_mk_right _ _)⟩

theorem vectorCurve_dot {ι : Type*} {D E : ℕ} {U V : ℝ → ι → FormalVec X X'}
    (hU : VectorCurve D U) (hV : VectorCurve E V) :
    ScalarCurve (D + E) (fun t i => formalDot (U t i) (V t i)) := by
  intro i j hj m
  classical
  let S := dotLegs m ×ˢ dotLegs m
  have hterm (p : Leg X X' × Leg X X') : FormalCurve (D + E + 0)
      (fun t => U t i p.1 * V t i p.2 * PowerSeries.C (letter p.1 p.2)) :=
    formalCurve_mul (formalCurve_mul (hU i p.1) (hV i p.2)) (formalCurve_const _ 0)
  have he (t : ℝ) : MvPowerSeries.coeff m (PowerSeries.coeff j
      (formalDot (U t i) (V t i))) =
      ∑ p ∈ S, MvPowerSeries.coeff m (PowerSeries.coeff j
        (U t i p.1 * V t i p.2 * PowerSeries.C (letter p.1 p.2))) := by
    rw [formalDot, formalSum, PowerSeries.coeff_mk]
    change (∑' p, _) = _
    exact tsum_eq_sum fun _ hp => dot_term_vanish hp
  simp only [he]
  exact curve_sum S (fun p _ => hterm p j hj m)

theorem vectorCurve_tang {ι : Type*} {D E : ℕ} {U V : ℝ → ι → FormalVec X X'}
    (hU : VectorCurve D U) (hV : VectorCurve E V) :
    VectorCurve (2 * D + E) (fun t i => formalTang (U t i) (V t i)) := by
  apply vectorCurve_mono (vectorCurve_sub hV (vectorCurve_smul (vectorCurve_dot hU hV) hU))
  omega

theorem kernelCurve_mul {ι κ η : Type*} {D E : ℕ}
    {A : ℝ → ι → κ → ℝ} {B : ℝ → κ → η → ℝ}
    (hA : KernelCurve D A) (hB : KernelCurve E B)
    (hs : ∀ t i j, Summable fun k => A t i k * B t k j) :
    KernelCurve (D + E) (fun t i j => ∑' k, A t i k * B t k j) :=
  fun i j => curve_tsum (fun k => curve_mul (hA i k) (hB k j)) (fun t _ => hs t i j)

end SigmaModel.FormalBoundsEstimates
