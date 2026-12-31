module

public import SigmaModel.Proofs.Cost.PathLength.LossFields
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth future rotation coefficients for the fixed-rotation estimate, L5081–L5085
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.Elementwise
open Classical

namespace SigmaModel.CostPathLength

open FormCalc

/-- The squared length of a skew matrix in the signed lift basis. -/
theorem coefficient_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose = -M) :
    (∑ τ : Bg.RotPlane n, (-M τ.1.1 τ.1.2) ^ 2) = soNormSq M := by
  have h := ((LabelBasis.proof Unit n).1 (fun _ => M) (fun _ => hM)).2
  simpa only [labelCoeff, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
    neg_sq] using h.symm

/-- The signed coefficients in the lift basis recover the matrix action. -/
theorem coefficient_action {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose = -M)
    (v : Amb n) :
    (∑ τ : Bg.RotPlane n, (-M τ.1.1 τ.1.2) • Bg.planeGenerator τ v) =
      Matrix.toEuclideanLin M v := by
  have h := ((LabelBasis.proof Unit n).1 (fun _ => M) (fun _ => hM)).1 ()
  simp only [labelCoeff, unitRot, ite_true, Fintype.sum_prod_type, Finset.univ_unique,
    Finset.sum_singleton] at h
  conv_rhs => rw [h]
  rw [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro τ _
  rw [map_smul, LinearMap.smul_apply, FormCalc.Cost.planeGen_eq_neg, smul_neg, neg_smul]

namespace HistoryPath

variable {n J : ℕ} {X : TorusChain} (D : HistoryPath X n J)

/-- Negative upper-triangular matrix coordinates in the lift convention. -/
@[expose] noncomputable def coeff (E : Matrix (Fin n) (Fin n) ℝ) {i : ℕ}
    (hi : i < D.levels.length) (a : LiftLabel (X.Grp (0 + D.k i)) n) (ω : X.LocHistory J n) :=
  let y := cast (congrArg X.Grp (Nat.zero_add (D.k i))) a.1
  Neg.neg (D.coarseV E hi y ω a.2.1.1 a.2.1.2)

theorem coarseV_skew (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E) {i : ℕ}
    (hi : i < D.levels.length) (y : X.Grp (D.k i)) (ω : X.LocHistory J n) :
    (D.coarseV E hi y ω).transpose = -D.coarseV E hi y ω := by
  dsimp only [coarseV]
  split_ifs
  · exact D.V_skew E hE _ _ _
  · simp

theorem coeff_size (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E) {i : ℕ}
    (hi : i < D.levels.length) (y : X.Grp (0 + D.k i)) (ω : X.LocHistory J n) :
    Real.sqrt (∑ τ : Bg.RotPlane n, D.coeff E hi (y, τ) ω ^ 2) =
      Real.sqrt (soNormSq (D.coarseV E hi (cast (congrArg X.Grp (Nat.zero_add _)) y) ω)) := by
  dsimp only [coeff, Prod.fst, Prod.snd]
  exact congrArg Real.sqrt (coefficient_sq _ (D.coarseV_skew E hE hi _ ω))

theorem coeff_size_read (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E) {i : ℕ}
    (hi : i < D.levels.length) (x : X.Grp 0) (ω : X.LocHistory J n) :
    Real.sqrt (∑ τ : Bg.RotPlane n, D.coeff E hi (X.liftAncestor D.g 0 (D.k i) x, τ) ω ^ 2) =
      if x ∈ D.S then Real.sqrt (soNormSq (D.V E i x ω)) else 0 := by
  rw [D.coeff_size E hE hi]
  change Real.sqrt (soNormSq (D.coarseV E hi (ancestorAt X D.g (D.k i) x) ω)) = _
  rw [D.coarseV_read E hi]
  split_ifs <;> simp [soNormSq]

theorem coeff_fixes (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E) {i : ℕ}
    (hi : i < D.levels.length) (y : X.Grp (0 + D.k i)) (ω : X.LocHistory J n) :
    liftGenerator (fun a => D.coeff E hi a ω) y
      (ω ⟨0 + D.k i, by have := (D.k_le hi).trans D.m_le; omega⟩ y) = 0 := by
  let z := cast (congrArg X.Grp (Nat.zero_add (D.k i))) y
  have hk := (D.k_le hi).trans D.m_le
  have hread : ω ⟨0 + D.k i, by omega⟩ y = ω ⟨D.k i, by omega⟩ z := by
    have hcast (a b : ℕ) (h : a = b) (ha : a ≤ J) (u : X.Grp a) :
        ω ⟨a, Nat.lt_succ_of_le ha⟩ u =
          ω ⟨b, by omega⟩ (cast (congrArg X.Grp h) u) := by
      subst b
      rfl
    exact hcast _ _ (Nat.zero_add _) (by omega) _
  rw [hread]
  simp only [liftGenerator, sum_apply, smul_apply,
    coeff]
  rw [coefficient_action _ (D.coarseV_skew E hE hi z ω)]
  dsimp only [coarseV]
  split_ifs with hs
  · have he : D.spin ω (D.representative hk z) (D.k i) = ω ⟨D.k i, by omega⟩ z := by
      rw [spin, ancestorSpin_eq ω hk, D.representative_ancestor]
    rw [← he]
    exact D.V_fixes E hE i _ ω
  · simp

theorem coeff_size_le_one (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.transpose = -E)
    (hN : soNormSq E ≤ 1) {i : ℕ} (hi : i < D.levels.length)
    (y : X.Grp (0 + D.k i)) (ω : X.LocHistory J n) :
    Real.sqrt (∑ τ : Bg.RotPlane n, D.coeff E hi (y, τ) ω ^ 2) ≤ 1 := by
  rw [D.coeff_size E hE hi]
  dsimp only [coarseV]
  split_ifs
  · rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((D.V_norm_le E hE i _ ω).trans hN)
  · simp [soNormSq]

/-- Support of the coefficients consists of cells contained in the supported union. -/
theorem coeff_support (E : Matrix (Fin n) (Fin n) ℝ) {i : ℕ} (hi : i < D.levels.length)
    (a : LiftLabel (X.Grp (0 + D.k i)) n) (ω : X.LocHistory J n)
    (ha : D.coeff E hi a ω ≠ 0) :
    X.liftResamplingSites D.g (D.k i) {a.1} ⊆ D.S := by
  intro x hx
  have he := (Finset.mem_filter.mp hx).2
  have he' : X.liftAncestor D.g 0 (D.k i) x = a.1 := Finset.mem_singleton.mp he
  let z := cast (congrArg X.Grp (Nat.zero_add (D.k i))) a.1
  let y := D.representative ((D.k_le hi).trans D.m_le) z
  have hy : y ∈ D.S := by
    by_contra! h
    apply ha
    simp [coeff, coarseV, z, y, h]
  apply D.saturated _ (D.k_le hi) y x ?_ hy
  rw [D.representative_ancestor]
  rw [ancestorAt, he']

/-- Ambient history read at a prescribed ancestor. -/
@[expose] def ambientRead (q : ∀ j : Fin (J + 1), X.Grp j → Amb n) (x : X.Grp 0)
    (k : ℕ) : Amb n :=
  q ⟨min k J, Nat.lt_succ_of_le (min_le_right k J)⟩
    (cast (congrArg X.Grp (Nat.zero_add _)) (X.liftAncestor D.g 0 (min k J) x))

theorem ambientRead_smooth (x : X.Grp 0) (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => D.ambientRead q x k) := by
  unfold ambientRead
  exact (contDiff_apply ℝ _ _).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (J + 1) => X.Grp j → Amb n) _).contDiff

/-- Horizontal projection is polynomial on ambient coordinates. -/
theorem horizontal_smooth {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (e : U → Amb n) (A : U → Matrix (Fin n) (Fin n) ℝ)
    (he : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e) (hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => horizontalPart (e q) (A q)) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [horizontalPart, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  have he' (k : Fin n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => e q k) :=
    (show Amb n →L[ℝ] ℝ from EuclideanSpace.proj k).contDiff.comp he
  have hA' (i j : Fin n) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => A q i j) :=
    (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ _ i).comp hA)
  fun_prop

/-- The same path on ambient spins is a polynomial, with no normalization. -/
@[expose] noncomputable def ambientRetain (q : ∀ j : Fin (J + 1), X.Grp j → Amb n)
    (x : X.Grp 0) (E : Matrix (Fin n) (Fin n) ℝ) (ks : List ℕ) :=
  ks.foldl (fun A k => horizontalPart (D.ambientRead q x k) A) E

theorem ambientRetain_smooth (x : X.Grp 0) (E : Matrix (Fin n) (Fin n) ℝ) (ks : List ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => D.ambientRetain q x E ks) := by
  have h (ks : List ℕ) (E : (∀ j : Fin (J + 1), X.Grp j → Amb n) →
      Matrix (Fin n) (Fin n) ℝ) (hE : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) E) :
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => D.ambientRetain q x (E q) ks) := by
    induction ks generalizing E with
    | nil => exact hE
    | cons k ks ih =>
      exact ih _ (horizontal_smooth _ _ (D.ambientRead_smooth x k) hE)
  exact h _ _ contDiff_const

theorem ambientRetain_eq (ω : X.LocHistory J n) (x : X.Grp 0)
    (E : Matrix (Fin n) (Fin n) ℝ) (ks : List ℕ) :
    D.ambientRetain (fun j => Bg.ambientConfig (ω j)) x E ks = retain (D.spin ω x) E ks := by
  rfl

/-- Smooth ambient representative of the entire coarse coefficient array. -/
theorem coeff_smooth (E : Matrix (Fin n) (Fin n) ℝ) {i : ℕ} (hi : i < D.levels.length) :
    ∃ F : (∀ j : Fin (J + 1), X.Grp j → Amb n) → LiftLabel (X.Grp (0 + D.k i)) n → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
        ∀ ω a, F (fun j => Bg.ambientConfig (ω j)) a = D.coeff E hi a ω := by
  let x (a : LiftLabel (X.Grp (0 + D.k i)) n) :=
    D.representative ((D.k_le hi).trans D.m_le)
      (cast (congrArg X.Grp (Nat.zero_add (D.k i))) a.1)
  let F (q : ∀ j : Fin (J + 1), X.Grp j → Amb n) (a : LiftLabel (X.Grp (0 + D.k i)) n) :=
    if x a ∈ D.S then
      Neg.neg ((verticalPart (D.ambientRead q (x a) (D.k i))
        (D.ambientRetain q (x a) E (D.levels.take i))) a.2.1.1 a.2.1.2)
    else 0
  refine ⟨F, contDiff_pi.mpr fun a => ?_, ?_⟩
  · by_cases ha : x a ∈ D.S
    · have hs := D.ambientRead_smooth (x a) (D.k i)
      have hr := D.ambientRetain_smooth (x a) E (D.levels.take i)
      have hv := hr.sub (horizontal_smooth _ _ hs hr)
      have hc := (contDiff_pi.mp (contDiff_pi.mp hv a.2.1.1) a.2.1.2).neg
      simpa only [F, ha, ite_true, verticalPart, Pi.sub_apply] using hc
    · simpa only [F, ha, ite_false] using (contDiff_const : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun _ : ∀ j : Fin (J + 1), X.Grp j → Amb n => (0 : ℝ)))
  · intro ω a
    unfold F coeff coarseV
    by_cases ha : x a ∈ D.S <;>
      simp only [x, ha, ite_true, ite_false, neg_zero, Matrix.zero_apply,
        V, incoming, ambientRetain_eq, ambientRead, spin, costAncestorSpin, Bg.ambientConfig]

/-- The discarded coefficients depend only on the history at and above
the level where they are discarded. -/
theorem coeff_future (E : Matrix (Fin n) (Fin n) ℝ) {i : ℕ} (hi : i < D.levels.length)
    (a : LiftLabel (X.Grp (0 + D.k i)) n) :
    X.IsLocFuture (D.k i) (D.coeff E hi a) := by
  obtain ⟨F, hF, hread⟩ := D.coeff_smooth E hi
  have hcont : Continuous (fun ω : X.LocHistory J n => fun j => Bg.ambientConfig (ω j)) := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro x
    exact continuous_subtype_val.comp ((continuous_apply x).comp (continuous_apply j))
  have hmeas : Measurable (D.coeff E hi a) := by
    have h := ((continuous_apply a).comp (hF.continuous.comp hcont)).measurable
    exact (show (fun ω => F (fun j => Bg.ambientConfig (ω j)) a) = D.coeff E hi a from
      funext fun ω => hread ω a) ▸ h
  refine ⟨hmeas, ?_⟩
  intro ω ω' he
  let x := D.representative ((D.k_le hi).trans D.m_le)
    (cast (congrArg X.Grp (Nat.zero_add (D.k i))) a.1)
  have hs (k : ℕ) (hk : D.k i ≤ k) (hk' : k ≤ J) :
      D.spin ω x k = D.spin ω' x k := by
    rw [spin, ancestorSpin_eq ω hk', spin, ancestorSpin_eq ω' hk',
      he ⟨k, Nat.lt_succ_of_le hk'⟩ hk]
  have hlist (k : ℕ) (hk : k ∈ D.levels.take i) : D.k i ≤ k ∧ k ≤ J := by
    obtain ⟨j, hj, he'⟩ := List.mem_iff_getElem.mp hk
    have hj' : j < D.levels.length := by rw [List.length_take] at hj; omega
    have hji : j ≤ i := by rw [List.length_take] at hj; omega
    have hk' : k = D.k j := by
      change k = level D.B D.m j
      rw [level_eq hj']
      rw [List.getElem_take] at he'
      exact he'.symm
    rw [hk']
    exact ⟨level_antitone hji hi, (D.k_le hj').trans D.m_le⟩
  have hret (ks : List ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
      (ha : ∀ k ∈ ks, D.spin ω x k = D.spin ω' x k) :
      retain (D.spin ω x) A ks = retain (D.spin ω' x) A ks := by
    induction ks generalizing A with
    | nil => rfl
    | cons k ks ih =>
      simp only [retain, List.foldl_cons, ha k (List.mem_cons_self ..)]
      exact ih _ (fun k hk => ha k (List.mem_cons_of_mem _ hk))
  have he' : D.V E i x ω = D.V E i x ω' := by
    unfold V incoming
    rw [hs _ le_rfl ((D.k_le hi).trans D.m_le),
      hret _ _ (fun k hk => hs k (hlist k hk).1 (hlist k hk).2)]
  unfold coeff coarseV
  change -(if x ∈ D.S then D.V E i x ω else 0) a.2.1.1 a.2.1.2 =
    -(if x ∈ D.S then D.V E i x ω' else 0) a.2.1.1 a.2.1.2
  rw [he']

end HistoryPath

end SigmaModel.CostPathLength

