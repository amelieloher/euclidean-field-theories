module

public import SigmaModel.Proofs.Tools.SpinJet.Continuity
public import SigmaModel.Proofs.Obs.Jets.InverseJet
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! Uniform chart bounds for MovedLong (L1818, L1871–L1878).
The order-dependent constants are independent of the number of spin sites. -/

public section

namespace SigmaModel.MovedLongAux

open Bg ObsJets Filter ContinuousLinearMap
open scoped Topology Matrix

/-- A normalized spin chart with weights at most one has a uniform derivative budget.
The test uses independent rotation fields for each differentiation direction. -/
theorem chart_budget (r : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {I : Type} [Fintype I] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
      (w : I → ℝ) (q : Config I n) (f : (I → Amb n) → 𝕜) (N : ℝ),
      (∀ i, 0 < w i ∧ w i ≤ 1) → 0 ≤ N →
      (∀ (m : ℕ) (A : Fin m → I → Skew n),
        ContDiffAt ℝ r (fun z => f (fun i => (rotateSpins A z q i : Amb n))) 0) →
      (∀ m ≤ r, ∀ A : Fin m → I → Skew n,
        (∀ j i v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          w i * ‖v‖) →
        ‖iteratedFDeriv ℝ m (fun z => f (fun i => (rotateSpins A z q i : Amb n))) 0
          (fun j => Pi.single j 1)‖ ≤ N) →
      LiftFlatScore.JetAt r (f ∘ moveSpins w q) 0 (C * N) := by
  obtain ⟨D, hD, hd⟩ := liftedChart_bound r
  obtain ⟨C, hC, hc⟩ := inverse_chart_jet_bound r D hD
  refine ⟨C, hC, ?_⟩
  intro I _ n 𝕜 _ w q f N hw hN hs hb
  have hf := (Tools.ambientSmooth_of_rotations w q f (fun i => (hw i).1)).mpr hs
  refine ⟨hf, hc _ _ N hN hf (liftedChart_smooth w q) (liftedChart_zero _ _)
    (liftedChart_hasFDerivAt (fun i => (hw i).1) q).fderiv (hd hw q) ?_⟩
  intro j hj
  let R := fun v => f fun i => rotated (w i) (q i) (siteLift q i) v
  have he : R =ᶠ[𝓝 0] (f ∘ moveSpins w q) ∘ liftedChart w q :=
    (liftedChart_spec (fun i => (hw i).1) q).symm.fun_comp f
  have hf' : ContDiffAt ℝ j (f ∘ moveSpins w q) (liftedChart w q 0) := by
    simpa only [liftedChart_zero] using hf.of_le (show (j : WithTop ℕ∞) ≤ r by exact_mod_cast hj)
  have hr : ContDiffAt ℝ j R 0 :=
    (hf'.comp 0 (liftedChart_smooth w q)).congr_of_eventuallyEq he
  rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ he j).eq_of_nhds]
  apply multilinear_norm_le hN
  intro v hv
  let L := directionSum v
  have hl := iterated_linear_precomp L (f := R) (j := j) (x := 0)
    (by simpa only [map_zero] using hr)
  have hL := DFunLike.congr_fun hl (fun j => Pi.single j (1 : ℝ))
  simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    directionSum_single] at hL
  have hfun : R ∘ L = fun z : Fin j → ℝ => f fun i =>
      (rotateSpins (liftDirections w q v) z q i : Amb n) :=
    funext fun z => congrArg f (funext fun i => rotated_directionSum w q v z i)
  rw [← hL, hfun]
  exact hb j hj _ (liftDirections_bound (fun i => (hw i).1) q v hv)

/-- The product has the same jet budget as each coordinate for the supremum norm. -/
theorem pi_budget {I D W : Type} [Fintype I] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ} {q : D → I → W} {a : D} {B : ℝ}
    (hB : 0 ≤ B) (hq : ∀ i, LiftFlatScore.JetAt r (fun z => q z i) a B) :
    LiftFlatScore.JetAt r q a B := by
  have hs : ContDiffAt ℝ r q a := contDiffAt_pi.mpr fun i => (hq i).smooth
  refine ⟨hs, fun j hj => ?_⟩
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let P : (I → W) →L[ℝ] W := ContinuousLinearMap.proj i
  have he := congrArg (fun A : D [×j]→L[ℝ] W => A v)
    (P.iteratedFDeriv_comp_left hs (by exact_mod_cast hj))
  change iteratedFDeriv ℝ j (fun y => q y i) a v = (iteratedFDeriv ℝ j q a v) i at he
  rw [← he]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hq i).norm_le j hj) (by positivity))

/-- Bounds for positive derivatives of a spin path yield the old jet in rescaled chart coordinates.
The rotation tests are only required at the initial configuration and on the finite read set. -/
theorem local_path_budget (r : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {G D 𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup D] [NormedSpace ℝ D]
      {n : ℕ} (I : Finset G) (w : G → ℝ) (q : D → Config G n) (a : D)
      (f : Config G n → 𝕜) (N B : ℝ),
      0 ≤ N → 1 ≤ B → (∀ i, 0 < w i ∧ w i ≤ 1) →
      DependsOn f (I : Set G) →
      (∀ (m : ℕ) (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => f (rotateSpins A z (q a))) 0) →
      (∀ m ≤ r, ∀ A : Fin m → G → Skew n,
        (∀ j i v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          w i * ‖v‖) →
        ‖iteratedFDeriv ℝ m (fun z => f (rotateSpins A z (q a))) 0
          (fun j => Pi.single j 1)‖ ≤ N) →
      (∀ i ∈ I, ContDiffAt ℝ r (fun z => (q z i : Amb n)) a) →
      (∀ i ∈ I, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun z => (q z i : Amb n)) a‖ ≤ B * w i) →
      LiftFlatScore.JetAt r (fun z => f (q z)) a (C * B ^ r * N) := by
  classical
  obtain ⟨C, hC, hc⟩ := chart_budget r
  refine ⟨r.factorial * C, by positivity, ?_⟩
  intro G D 𝕜 _ _ _ n I w q a f N B hN hB hw hloc hs hb hq hd
  let q₀ : Config I n := fun i => q a i
  let extend (p : Config I n) : Config G n := fun x =>
    if h : x ∈ I then p ⟨x, h⟩ else q a x
  let read (p : I → Amb n) : Config I n := fun i =>
    if h : p i ∈ Metric.sphere (0 : Amb n) 1 then ⟨p i, h⟩ else q₀ i
  have hread (p : Config I n) : read (ambientConfig p) = p := by
    funext i
    simp [read, ambientConfig]
  let g := f ∘ extend ∘ read
  have he (m : ℕ) (A : Fin m → I → Skew n) :
      (fun z => g (ambientConfig (rotateSpins A z q₀))) =
        fun z => f (rotateSpins (fun j x => if h : x ∈ I then A j ⟨x, h⟩ else 0) z (q a)) := by
    funext z
    simp only [g, Function.comp_apply, hread]
    apply hloc
    intro x hx
    change x ∈ I at hx
    simp [extend, rotateSpins, q₀, hx]
  have hg : LiftFlatScore.JetAt r (g ∘ moveSpins (fun i : I => w i) q₀) 0 (C * N) := by
    refine hc (fun i : I => w i) q₀ g N (fun i => hw i) hN ?_ ?_
    · intro m A
      change ContDiffAt ℝ r (fun z => g (ambientConfig (rotateSpins A z q₀))) 0
      rw [he m A]
      exact hs m _
    · intro m hm A hA
      let A' : Fin m → G → Skew n := fun j x => if h : x ∈ I then A j ⟨x, h⟩ else 0
      have hA' (j x v) : ‖Matrix.toEuclideanLin (A' j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          w x * ‖v‖ := by
        by_cases hx : x ∈ I
        · simpa [A', hx] using hA j ⟨x, hx⟩ v
        · simp [A', hx]
          exact mul_nonneg (hw x).1.le (norm_nonneg _)
      change ‖iteratedFDeriv ℝ m (fun z => g (ambientConfig (rotateSpins A z q₀))) 0
        (fun j => Pi.single j 1)‖ ≤ N
      rw [he m A]
      exact hb m hm A' hA'
  
  let t : D → I → Amb n := fun z i => (w i)⁻¹ • ((q z i : Amb n) - q a i)
  have hta : t a = 0 := by ext i; simp [t]
  have ht : LiftFlatScore.JetAt r t a B := by
    apply pi_budget (zero_le_one.trans hB)
    intro i
    have hsm := hq i i.property
    refine ⟨(hsm.sub contDiffAt_const).const_smul _, fun j hj => ?_⟩
    by_cases hj₀ : j = 0
    · subst j
      simp [t, norm_iteratedFDeriv_zero, zero_le_one.trans hB]
    · have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
      let F : D → Amb n := (fun z => (q z i : Amb n)) - fun _ => (q a i : Amb n)
      have hF : ContDiffAt ℝ j F a := (hsm.of_le hj').sub contDiffAt_const
      change ‖iteratedFDeriv ℝ j ((w i)⁻¹ • F) a‖ ≤ B
      rw [iteratedFDeriv_const_smul_apply hF]
      unfold F
      rw [iteratedFDeriv_sub_apply (hsm.of_le hj') contDiffAt_const,
        iteratedFDeriv_const_of_ne hj₀, Pi.zero_apply, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hw i).1)]
      calc
        _ ≤ (w i)⁻¹ * (B * w i) :=
          mul_le_mul_of_nonneg_left (hd i i.property j hj (Nat.pos_of_ne_zero hj₀))
            (inv_nonneg.mpr (hw i).1.le)
        _ = B := by field_simp [(hw i).1.ne']
  have hmove (z : D) : moveSpins (fun i : I => w i) q₀ (t z) =
      ambientConfig (fun i : I => q z i) := by
    funext i
    simp [moveSpins, normalizeVector, t, ambientConfig, q₀, smul_smul,
      (hw i).1.ne']
  have hcomp := ht.comp (show LiftFlatScore.JetAt r
    (g ∘ moveSpins (fun i : I => w i) q₀) (t a) (C * N) by rwa [hta])
  rw [max_eq_right hB] at hcomp
  have hfun : (g ∘ moveSpins (fun i : I => w i) q₀) ∘ t = fun z => f (q z) := by
    funext z
    simp only [Function.comp_apply, hmove, g, hread]
    apply hloc
    intro x hx
    change x ∈ I at hx
    simp [extend, hx]
  rw [hfun] at hcomp
  convert hcomp using 1
  ring

/-- One constant works for all derivative orders through eight. -/
theorem path_budget_le8 : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {G D 𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup D] [NormedSpace ℝ D]
      {n r : ℕ} (I : Finset G) (w : G → ℝ) (q : D → Config G n) (a : D)
      (f : Config G n → 𝕜) (N B : ℝ),
      r ≤ 8 → 0 ≤ N → 1 ≤ B → (∀ i, 0 < w i ∧ w i ≤ 1) →
      DependsOn f (I : Set G) →
      (∀ (m : ℕ) (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => f (rotateSpins A z (q a))) 0) →
      (∀ m ≤ r, ∀ A : Fin m → G → Skew n,
        (∀ j i v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
          w i * ‖v‖) →
        ‖iteratedFDeriv ℝ m (fun z => f (rotateSpins A z (q a))) 0
          (fun j => Pi.single j 1)‖ ≤ N) →
      (∀ i ∈ I, ContDiffAt ℝ r (fun z => (q z i : Amb n)) a) →
      (∀ i ∈ I, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun z => (q z i : Amb n)) a‖ ≤ B * w i) →
      LiftFlatScore.JetAt r (fun z => f (q z)) a (C * B ^ 8 * N) := by
  classical
  have h (r : Fin 9) := local_path_budget r
  choose b hb h using h
  let C := 1 + ∑ i, b i
  refine ⟨C, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hb i).le), ?_⟩
  intro G D 𝕜 _ _ _ n r I w q a f N B hr hN hB hw hloc hs hrot hq hd
  let i : Fin 9 := ⟨r, by omega⟩
  have ht := h i I w q a f N B hN hB hw hloc hs hrot hq hd
  have hi : b i ≤ C := by
    have h := Finset.single_le_sum (f := b) (s := Finset.univ)
      (fun i _ => (hb i).le) (Finset.mem_univ i)
    dsimp [C]
    linarith
  refine ht.mono ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hi (pow_le_pow_right₀ hB hr) (by positivity) ((hb i).le.trans hi)) hN

end SigmaModel.MovedLongAux


