module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec05.Trial.Transfer
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic

/-! The two cancellation identities for the degree-zero insertion. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace KPZ.OneStep

private theorem freeTransfer_one {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) {n : ℕ} (X : Fin n → Plane) :
    freeTransfer l r t (fun _ => 1) X = 1 := by
  let : IsMarkovKernel (Trial.transferKernel l n) := Trial.transferKernel_markov hl hlt n
  rw [← Trial.transferKernel_integral hr _ measurable_const]
  exact integral_const _ |>.trans (by simp)

private theorem freeTransfer_zero (l : ℝ≥0∞) {r t : ℝ} {n : ℕ} (X : Fin n → Plane) :
    freeTransfer l r t (fun _ => 0) X = 0 := by
  simp only [freeTransfer, mul_zero, integral_zero]
  split_ifs <;> rfl

public theorem freeTransfer_comp_perm (l : ℝ≥0∞) {r t : ℝ} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (f : (Fin n → Plane) → ℝ) (Z : Fin n → Plane) :
    freeTransfer l r t (fun X => f (X ∘ σ)) Z = freeTransfer l r t f (Z ∘ σ) := by
  let p : (Fin n → Plane) ≃ᵐ (Fin n → Plane) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => Plane) σ.symm
  have hp (X : Fin n → Plane) : p X = X ∘ σ := by
    funext j
    rw [show (p : (Fin n → Plane) → (Fin n → Plane)) = _ from
      MeasurableEquiv.coe_piCongrLeft σ.symm]
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  by_cases hrt : r < t
  · rw [freeTransfer, freeTransfer, ite_eq_left hrt, ite_eq_left hrt]
    have hv : MeasurePreserving p (volume : Measure (Fin n → Plane)) volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin n => Plane) σ.symm
    have hc : p ⁻¹' cellPi l n = cellPi l n := by
      ext X
      simp only [mem_preimage, cellPi, mem_univ_pi, hp, Function.comp_apply]
      constructor
      · intro h i; simpa only [σ.apply_symm_apply] using h (σ.symm i)
      · intro h i; exact h (σ i)
    let F (X : Fin n → Plane) :=
      (∏ i, transferDensity l r t ((Z ∘ σ) i) (X i)) * f X
    have hmap : (volume.restrict (cellPi l n)).map p = volume.restrict (cellPi l n) := by
      nth_rw 1 [← hc]
      rw [← Measure.restrict_map p.measurable (Trial.measurableSet_cellPi l n), hv.map_eq]
    have hi := integral_map_equiv (μ := volume.restrict (cellPi l n)) p F
    rw [hmap] at hi
    have he (X : Fin n → Plane) :
        F (p X) = (∏ i, transferDensity l r t (Z i) (X i)) * f (X ∘ σ) := by
      rw [hp]
      dsimp only [F, Function.comp_apply]
      rw [show (∏ i, transferDensity l r t (Z (σ i)) (X (σ i))) =
          ∏ i, transferDensity l r t (Z i) (X i) from
        Equiv.prod_comp σ (fun i => transferDensity l r t (Z i) (X i))]
    simp_rw [he] at hi
    exact hi.symm
  · simp only [freeTransfer, ite_eq_right hrt]

private theorem insertion_at_zero {n : ℕ} (W : Plane → ℝ)
    (F : ℕ → (Fin n → Plane) → ℝ) :
    insertion W F 0 = insertionAt W 0 (F 0) := by
  funext X
  norm_num [insertion, insertionAt]
  rfl

private theorem sum_Ioi_count (n : ℕ) :
    (∑ i : Fin n, ((Finset.Ioi i).card : ℝ)) = n*(n-1)/2 := by
  have h (i : Fin n) : (Finset.Ioi i).card = (Fin.rev i).val := by
    rw [Fin.card_Ioi, Fin.val_rev]
    omega
  simp_rw [h]
  rw [show (∑ i : Fin n, ((Fin.rev i).val : ℝ)) = ∑ i : Fin n, (i.val : ℝ) from
    Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i.val : ℝ))]
  cases n with
  | zero => simp
  | succ n =>
    have hh : (∑ i : Fin (n+1), i.val) * 2 = (n+1)*n := by
      rw [← Finset.sum_range (f := fun i : ℕ => i)]
      exact Finset.sum_range_id_mul_two (n+1)
    have hcast : ((∑ i : Fin (n+1), i.val : ℕ) : ℝ) * 2 =
        ((n+1 : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast (show (∑ i : Fin (n+1), i.val) * 2 = (n+1)*n by omega)
    rw [Nat.cast_sum] at hcast
    push_cast at hcast ⊢
    linarith only [hcast]

private theorem extend_ordered_pair {I : Type*} [DecidableEq I] {a b i j : I}
    (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm I, σ a = i ∧ σ b = j := by
  let e := Equiv.swap a i
  have ha : e a = i := Equiv.swap_apply_left _ _
  have hb : e b ≠ i := fun h => hab (e.injective (ha.trans h.symm))
  let p := Equiv.swap (e b) j
  refine ⟨e.trans p, ?_, ?_⟩
  · change p (e a) = i
    rw [ha]
    exact Equiv.swap_apply_of_ne_of_ne hb.symm hij
  · exact Equiv.swap_apply_left _ _

private theorem insertion_one_zero {n : ℕ} (W : Plane → ℝ) (X : Fin (n+2) → Plane) :
    insertion W (fun _ _ => 1) 0 X = 0 := by
  classical
  rw [insertion_at_zero, insertionAt_eq]
  let i₀ : Fin (n+2) := Fin.natAdd n 0
  let i₁ : Fin (n+2) := Fin.natAdd n 1
  let P (i j : Fin (n+2)) (σ : Equiv.Perm (Fin (n+2))) := W (X (σ i) - X (σ j))
  let R := ∑ σ, P i₀ i₁ σ
  have h₀₁ : i₀ ≠ i₁ := by
    intro h
    have hh := congrArg Fin.val h
    change n+0 = n+1 at hh
    omega
  have hpair (i j : Fin (n+2)) (hij : i ≠ j) : ∑ σ, P i j σ = R := by
    obtain ⟨e,h₀,h₁⟩ := extend_ordered_pair h₀₁ hij
    change _ = ∑ σ, P i₀ i₁ σ
    rw [← Equiv.sum_comp (Equiv.mulRight e) (P i₀ i₁)]
    exact Finset.sum_congr rfl fun σ _ => by
      change P i j σ = P i₀ i₁ (σ * e)
      simp only [P, Equiv.Perm.mul_apply, h₀, h₁]
  have hsum : (∑ σ : Equiv.Perm (Fin (n+2)), ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
      P (Fin.castAdd 2 i) (Fin.castAdd 2 j) σ) = n*(n-1)/2 * R := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ)]
    have he (i j : Fin n) (hj : j ∈ Finset.Ioi i) :
        (∑ σ, P (Fin.castAdd 2 i) (Fin.castAdd 2 j) σ) = R :=
      hpair _ _ (fun h => (ne_of_lt (Finset.mem_Ioi.mp hj)) (Fin.ext (congrArg (fun z : Fin (n+2) => z.val) h)))
    calc
      _ = ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, R :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => he i j hj
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, sum_Ioi_count]
  have hsum' : (∑ σ : Equiv.Perm (Fin (n+2)), ∑ i : Fin n, P (Fin.castAdd 2 i) i₀ σ) = n*R := by
    rw [Finset.sum_comm]
    have he (i : Fin n) : (∑ σ, P (Fin.castAdd 2 i) i₀ σ) = R := by
      apply hpair
      intro h
      have hh := congrArg Fin.val h
      change i.val = n+0 at hh
      omega
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ((↑(n+2).factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin (n+2)),
    (1 * ((∑ i : Fin n, ∑ j ∈ Finset.Ioi i, P (Fin.castAdd 2 i) (Fin.castAdd 2 j) σ) +
      (0-n) * (∑ i : Fin n, P (Fin.castAdd 2 i) i₀ σ) +
      (0-n)*(0-n-1)/2 * P i₀ i₁ σ)) = 0
  simp only [one_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hsum', ← show R = ∑ σ, P i₀ i₁ σ from rfl]
  ring

private theorem pairSum_perm {n : ℕ} (X : Fin n → Plane) (σ : Equiv.Perm (Fin n))
    (W : Plane → ℝ) (hW : ∀ x, W (-x) = W x) :
    (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, W (X (σ i)-X (σ j))) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, W (X i-X j) := by
  classical
  have he (Y : Fin n → Plane) :
      2 * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, W (Y i-Y j)) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then W (Y i-Y j) else 0 := by
    have e (i : Fin n) : Finset.Ioi i = Finset.univ.filter (i < ·) := by
      ext j
      simp
    simp_rw [e, Finset.sum_filter]
    rw [two_mul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h, h.ne]
    · simp
    · simp only [h, not_lt_of_gt h, ite_false, ite_true, zero_add, h.ne', ne_eq, not_false_eq_true]
      rw [← neg_sub]
      exact hW _
  apply (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0))
  change 2 * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, W ((X ∘ σ) i-(X ∘ σ) j)) = _
  rw [he, he]
  have h (i : Fin n) :
      (∑ j : Fin n, if i ≠ j then W (X (σ i)-X (σ j)) else 0) =
        ∑ j : Fin n, if σ i ≠ j then W (X (σ i)-X j) else 0 := by
    rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then W (X (σ i)-X j) else 0)]
    simp only [ne_eq, σ.injective.eq_iff]
  simp only [Function.comp_apply, h]
  exact Equiv.sum_comp σ (fun i => ∑ j : Fin n, if i ≠ j then W (X i-X j) else 0)

private theorem insertionAt_comp_perm {n : ℕ} (W : Plane → ℝ) (hW : ∀ x, W (-x) = W x)
    (σ : Equiv.Perm (Fin n)) (f : (Fin n → Plane) → ℝ) :
    insertionAt W 0 (fun X => f (X ∘ σ)) = insertionAt W 0 f := by
  classical
  let e : Equiv.Perm (Fin (n+2)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr σ (Equiv.refl (Fin 2)))).trans finSumFinEquiv
  have h₁ (i : Fin n) : e (Fin.castAdd 2 i) = Fin.castAdd 2 (σ i) := by
    simp only [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  have h₂ (i : Fin 2) : e (Fin.natAdd n i) = Fin.natAdd n i := by
    simp only [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl
  funext X
  rw [insertionAt_eq, insertionAt_eq]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight e)]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [show (Equiv.mulRight e) τ = τ*e from rfl, Equiv.Perm.mul_apply, h₁, h₂]
  have hF : firstPositions (X ∘ ⇑(τ*e)) = firstPositions (X ∘ ⇑τ) ∘ σ := by
    funext j
    simp only [firstPositions, Function.comp_apply, Equiv.Perm.mul_apply, h₁]
  rw [hF]
  rw [pairSum_perm (fun i => X (τ (Fin.castAdd 2 i))) σ W hW]
  rw [Equiv.sum_comp σ (fun i => W (X (τ (Fin.castAdd 2 i)) - X (τ (Fin.natAdd n 0))))]

public theorem profileTrialTest_comp_perm (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (s : ℝ) (D : ℕ → ℝ) (hW : ∀ j x, periodize l (trialProfile η d (D j)) (-x) =
      periodize l (trialProfile η d (D j)) x) {n : ℕ} {q : ℕ} (hq : 0 < q)
    (σ : Equiv.Perm (Fin n)) (f : (Fin n → Plane) → ℝ) (t : ℝ)
    (X : Fin (n+2*q) → Plane) :
    profileTrialTest η d l s D (fun Y => f (Y ∘ σ)) q t 0 X =
      profileTrialTest η d l s D f q t 0 X := by
  cases q with
  | zero => omega
  | succ q =>
    clear hq
    induction q generalizing t with
    | zero =>
      have hI (r : ℝ) :
          insertion (periodize l (trialProfile η d (D 0)))
            (profileTrialTest η d l s D (fun Y => f (Y ∘ σ)) 0 r) 0 =
            insertion (periodize l (trialProfile η d (D 0)))
            (profileTrialTest η d l s D f 0 r) 0 := by
        rw [insertion_at_zero, insertion_at_zero]
        simp only [profileTrialTest, ite_true]
        rw [show freeTransfer l s (s+r) (fun Y => f (Y ∘ σ)) =
          fun Y => freeTransfer l s (s+r) f (Y ∘ σ) from
            funext (freeTransfer_comp_perm l σ f)]
        exact insertionAt_comp_perm _ (hW 0) _ _
      change (∫ r in (0:ℝ)..t, freeTransfer l (s+r) (s+t)
        (insertion (periodize l (trialProfile η d (D 0)))
          (profileTrialTest η d l s D (fun Y => f (Y ∘ σ)) 0 r) 0) X) =
        ∫ r in (0:ℝ)..t, freeTransfer l (s+r) (s+t)
          (insertion (periodize l (trialProfile η d (D 0)))
            (profileTrialTest η d l s D f 0 r) 0) X
      simp only [hI]
    | succ q ih =>
      have hI (r : ℝ) :
          insertion (periodize l (trialProfile η d (D (q+1))))
            (profileTrialTest η d l s D (fun Y => f (Y ∘ σ)) (q+1) r) 0 =
            insertion (periodize l (trialProfile η d (D (q+1))))
            (profileTrialTest η d l s D f (q+1) r) 0 := by
        rw [insertion_at_zero, insertion_at_zero, funext (ih r)]
      change (∫ r in (0:ℝ)..t, freeTransfer l (s+r) (s+t)
        (insertion (periodize l (trialProfile η d (D (q+1))))
          (profileTrialTest η d l s D (fun Y => f (Y ∘ σ)) (q+1) r) 0) X) =
        ∫ r in (0:ℝ)..t, freeTransfer l (s+r) (s+t)
          (insertion (periodize l (trialProfile η d (D (q+1))))
            (profileTrialTest η d l s D f (q+1) r) 0) X
      simp only [hI]

public theorem profileTrialTest_one_zero {η : Mollifier} {d : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) {s : ℝ} (hs : 0 < s) (D : ℕ → ℝ)
    {n : ℕ} {q : ℕ} (hq : 0 < q) (t : ℝ) (X : Fin (n+2*q) → Plane) :
    profileTrialTest η d l s D (fun _ : Fin n → Plane => 1) q t 0 X = 0 := by
  cases q with
  | zero => omega
  | succ q =>
    clear hq
    induction q generalizing t with
    | zero =>
      rw [profileTrialTest]
      have hF (r : ℝ) :
          profileTrialTest η d l s D (fun _ : Fin n → Plane => 1) 0 r 0 =
            (fun _ => 1) := by
        funext Y
        simp only [profileTrialTest, ite_true]
        exact freeTransfer_one hl hlt hs Y
      have hI (r : ℝ) : insertion (periodize l (trialProfile η d (D 0)))
          (profileTrialTest η d l s D (fun _ : Fin n → Plane => 1) 0 r) 0 = fun _ => 0 := by
        funext Y
        rw [insertion_at_zero, hF]
        exact congrFun (insertion_at_zero _ (fun _ (_ : Fin n → Plane) => (1 : ℝ))).symm Y |>.trans
          (insertion_one_zero _ Y)
      simp only [hI, freeTransfer_zero, intervalIntegral.integral_zero]
    | succ q ih =>
      rw [profileTrialTest]
      have hI (r : ℝ) : insertion (periodize l (trialProfile η d (D (q+1))))
          (profileTrialTest η d l s D (fun _ : Fin n → Plane => 1) (q+1) r) 0 = fun _ => 0 := by
        funext Y
        rw [insertion_at_zero, show profileTrialTest η d l s D
          (fun _ : Fin n → Plane => 1) (q+1) r 0 = fun _ => 0 from
          funext (fun Z => ih r Z)]
        simp only [insertionAt_eq, zero_mul, Finset.sum_const_zero, mul_zero]
      simp only [hI, freeTransfer_zero, intervalIntegral.integral_zero]

end KPZ.OneStep
