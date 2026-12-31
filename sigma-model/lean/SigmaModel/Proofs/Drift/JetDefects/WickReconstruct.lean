module

public import SigmaModel.Proofs.Drift.JetDefects.Reconstruct
public import SigmaModel.Proofs.Drift.MapFolding.GaussianActionFamily

/-!
# Even finite Wick polynomials for DriftFiniteJetDefects, L2260–2271

The mean of a vertex retains only even degrees. A centered pair retains
at least one joining covariance, so the largest external degree is six.
-/

public section

open Finset MeasureTheory
open scoped Matrix
open SigmaModel.Bg SigmaModel.Bg.WickPairings
open SigmaModel.DriftMapFold

namespace SigmaModel.DriftJetDefects

noncomputable section

variable {E J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LinearOrder J] [Fintype κ] [DecidableEq κ]

theorem masked_mean_reconstruct (S : Finset ℕ) (K : Matrix κ κ ℝ) (hK : K.PosSemidef)
    (A N : Finset J) (hN : N ⊆ A) (a : J → κ) (L : J → E →L[ℝ] ℝ)
    (hdegree : ∀ m ≤ A.card, m % 2 = 0 → m ∈ S) (hA : A.card % 2 = 0) (v : E) :
    homogeneousSum S (fun v => ∫ z, ∏ j ∈ A,
      ((if j ∈ N then z (a j) else 0) + L j v) ∂gaussianCoords 0 K) v =
      ∫ z, ∏ j ∈ A, ((if j ∈ N then z (a j) else 0) + L j v) ∂gaussianCoords 0 K := by
  classical
  simp_rw [masked_moment K hK A N hN a L, meanSlotProduct]
  rw [homogeneousSum_sum S _ _ _ (fun U _ m _ =>
    contDiffAt_const.mul (contDiffAt_prod fun j _ => (L j).contDiff.contDiffAt))]
  refine sum_congr rfl fun U hU => ?_
  apply homogeneousSum_weighted_prod
  by_cases hp : ∃ π : Finpartition U, IsPairing π
  · obtain ⟨π, hp⟩ := hp
    right
    have hu := (mem_powerset.mp hU).trans hN
    have hc := card_sdiff_of_subset hu
    have he := even_card hp
    have hle := card_le_card hu
    apply hdegree <;> omega
  · left
    unfold sumWeights
    apply sum_eq_zero
    intro π hπ
    exact (hp ⟨π, (mem_filter.mp hπ).2⟩).elim

theorem masked_pair_reconstruct (S : Finset ℕ) (K : Matrix κ κ ℝ) (hK : K.PosSemidef)
    (A B N M : Finset J) (hN : N ⊆ A) (hM : M ⊆ B) (hAB : Disjoint A B)
    (a : J → κ) (L : J → E →L[ℝ] ℝ)
    (hdegree : ∀ m, m + 2 ≤ A.card + B.card → m % 2 = 0 → m ∈ S)
    (hA : A.card % 2 = 0) (hB : B.card % 2 = 0) (v : E) :
    let μ := gaussianCoords 0 K
    let p (v : E) (z : κ → ℝ) := ∏ j ∈ A, ((if j ∈ N then z (a j) else 0) + L j v)
    let q (v : E) (z : κ → ℝ) := ∏ j ∈ B, ((if j ∈ M then z (a j) else 0) + L j v)
    homogeneousSum S (fun v =>
      ∫ z, (p v z - ∫ x, p v x ∂μ) * (q v z - ∫ x, q v x ∂μ) ∂μ) v =
      ∫ z, (p v z - ∫ x, p v x ∂μ) * (q v z - ∫ x, q v x ∂μ) ∂μ := by
  classical
  intro μ p q
  let F (U V : Finset J) := (A \ U) ∪ (B \ V)
  let W (U V : Finset J) :=
    ∑ π ∈ ((univ : Finset (Finpartition (U ∪ V))).filter IsPairing).filter
      (fun π => ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V), pairingWeight K a π
  have he (v : E) : (∫ z, (p v z - ∫ x, p v x ∂μ) *
      (q v z - ∫ x, q v x ∂μ) ∂μ) =
      ∑ U ∈ N.powerset, ∑ V ∈ M.powerset, W U V * ∏ j ∈ F U V, L j v := by
    rw [masked_coord_covariance K hK A B N M hN hM hAB a (fun j => L j v)]
    exact sum_congr rfl fun U _ => sum_congr rfl fun V _ => mul_comm _ _
  simp_rw [he]
  have hs (U V : Finset J) (m : ℕ) :
      ContDiffAt ℝ m (fun v => W U V * ∏ j ∈ F U V, L j v) 0 :=
    contDiffAt_const.mul (contDiffAt_prod fun j _ => (L j).contDiff.contDiffAt)
  rw [homogeneousSum_sum S _ _ _ (fun U _ m _ => ContDiffAt.sum fun V _ => hs U V m)]
  refine sum_congr rfl fun U hU => ?_
  rw [homogeneousSum_sum S _ _ _ (fun V _ m _ => hs U V m)]
  refine sum_congr rfl fun V hV => ?_
  apply homogeneousSum_weighted_prod
  by_cases hp : ∃ π : Finpartition (U ∪ V), IsPairing π ∧
      ¬ ∀ b ∈ π.parts, b ⊆ U ∨ b ⊆ V
  · obtain ⟨π, hp, hj⟩ := hp
    right
    have hu := (mem_powerset.mp hU).trans hN
    have hv := (mem_powerset.mp hV).trans hM
    have hc := card_sdiff_of_subset hu
    have hd := card_sdiff_of_subset hv
    have he := even_card hp
    have hcard := card_union_of_disjoint (hAB.mono hu hv)
    have hF := card_union_of_disjoint (hAB.mono (sdiff_subset (s := A) (t := U))
      (sdiff_subset (s := B) (t := V)))
    have hnon : π.parts.Nonempty := by
      by_contra hn
      simp [not_nonempty_iff_eq_empty.mp hn] at hj
    have hpos := card_pos.mpr hnon
    have hlu := card_le_card hu
    have hlv := card_le_card hv
    change (F U V).card ∈ S
    unfold F
    apply hdegree <;> omega
  · left
    unfold W
    apply sum_eq_zero
    intro π hπ
    exact (hp ⟨π, (mem_filter.mp (mem_filter.mp hπ).1).2, (mem_filter.mp hπ).2⟩).elim

end

section Vertices

open ActionMonomial

variable {d : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]

theorem action_mean_reconstruct (S : Finset ℕ) (A : ActionMonomial d X Y)
    (P : X → Y → ℝ) (K : Matrix (X × Fin d) (X × Fin d) ℝ) (hK : K.PosSemidef)
    (fallback : X × Fin d) (v : Y → Amb d)
    (hA : A.degree % 2 = 0) (hdegree : ∀ m ≤ A.degree, m % 2 = 0 → m ∈ S) :
    let f (v : Y → Amb d) := ∫ z, A.eval (gaussianField P z v) v ∂gaussianCoords 0 K
    homogeneousSum S f v = f v := by
  intro f
  simp only [f, eval_gaussianField A P fallback, integral_const_mul]
  have hc (m : ℕ) : ContDiffAt ℝ m (fun v : Y → Amb d =>
      ∫ z, ∏ i : Fin A.degree,
        ((if i ∈ A.noiseSlots then z (A.noiseCoord fallback i) else 0) +
        A.meanSlot P i v) ∂gaussianCoords 0 K) 0 := by
    simp_rw [masked_moment K hK univ A.noiseSlots (subset_univ _) (A.noiseCoord fallback)]
    exact ContDiffAt.sum fun U _ => contDiffAt_const.mul
      (contDiffAt_prod fun i _ => (A.meanSlot P i).contDiff.contDiffAt)
  rw [homogeneousSum_const_mul S A.coefficient _ v (fun m _ => hc m)]
  congr 1
  exact masked_mean_reconstruct S K hK univ A.noiseSlots (subset_univ _)
    (A.noiseCoord fallback) (A.meanSlot P) (by simpa using hdegree) (by simpa using hA) v

theorem action_pair_reconstruct (S : Finset ℕ) (A B : ActionMonomial d X Y)
    (P : X → Y → ℝ) (K : Matrix (X × Fin d) (X × Fin d) ℝ) (hK : K.PosSemidef)
    (fallback : X × Fin d) (v : Y → Amb d)
    (hA : A.degree % 2 = 0) (hB : B.degree % 2 = 0)
    (hdegree : ∀ m, m + 2 ≤ A.degree + B.degree → m % 2 = 0 → m ∈ S) :
    homogeneousSum S (A.gaussianPairCovariance B P K) v =
      A.gaussianPairCovariance B P K v := by
  let := pairSlotsOrder A B
  have he : A.gaussianPairCovariance B P K =
      fun v => (A.coefficient * B.coefficient) * A.maskedPairCovariance B P K fallback v :=
    funext (gaussianPairCovariance_eq_masked A B P K fallback)
  rw [he]
  by_cases hzero : A.coefficient * B.coefficient = 0
  · rw [hzero]
    simpa only [zero_mul] using homogeneousSum_const_mul S 0 (fun _ : Y → Amb d => 0)
      v (fun _ _ => contDiffAt_const)
  have hc (m : ℕ) : ContDiffAt ℝ m (maskedPairCovariance A B P K fallback) 0 := by
    have h := (gaussianPairCovariance_smooth A B P K hK fallback m).contDiffAt
      (x := (0 : Y → Amb d))
    rw [he] at h
    have h' := (contDiffAt_const (c := (A.coefficient * B.coefficient)⁻¹)).mul h
    convert h' using 1
    funext v
    rw [← mul_assoc, inv_mul_cancel₀ hzero, one_mul]
  rw [homogeneousSum_const_mul _ _ _ _ (fun m _ => hc m)]
  congr 1
  unfold maskedPairCovariance
  convert masked_pair_reconstruct S K hK (slotsLeft A B) (slotsRight A B)
    (noiseLeft A B) (noiseRight A B) (noiseLeft_subset A B) (noiseRight_subset A B)
    (pairSlots_disjoint A B) (noisePair A B fallback) (meanPair A B P)
    (by simpa [slotsLeft, slotsRight] using hdegree)
    (by simpa [slotsLeft] using hA) (by simpa [slotsRight] using hB) v using 1 <;>
      congr! 12 <;> split <;> simp_all

theorem gaussian_reconstruct {A B : Type} [Fintype A] [Fintype B]
    (Q : Matrix Y X ℝ) (T : DriftTensors d X) (C : Matrix X X ℝ)
    (V : A → ActionMonomial d X Y) (W : B → ActionMonomial d X Y)
    (hT : ∀ u v, driftActionTerms Q T u v = (∑ a, (V a).eval u v, ∑ b, (W b).eval u v))
    (hV : ∀ a, (V a).degree ≤ 4 ∧ (V a).degree % 2 = 0)
    (hW : ∀ b, (W b).degree ≤ 6 ∧ (W b).degree % 2 = 0)
    (fallback : X × Fin d) (v : Y → Amb d)
    (hK : (Matrix.of (fun x y : X × Fin d => if x.2 = y.2 then C x.1 y.1 else 0)).PosSemidef) :
    homogeneousSum {0, 2, 4} (fun v => (driftGaussianTerms Q T C v).1) v =
      (driftGaussianTerms Q T C v).1 ∧
    homogeneousSum {0, 2, 4, 6} (fun v => (driftGaussianTerms Q T C v).2) v =
      (driftGaussianTerms Q T C v).2 := by
  classical
  let P : X → Y → ℝ := C * Qᵀ
  let K : Matrix (X × Fin d) (X × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then C x.1 y.1 else 0
  have hK' : K.PosSemidef := hK
  let f (a : A) (v : Y → Amb d) := ∫ z, (V a).eval (gaussianField P z v) v ∂gaussianCoords 0 K
  let g (b : B) (v : Y → Amb d) := ∫ z, (W b).eval (gaussianField P z v) v ∂gaussianCoords 0 K
  let h (a b : A) := (V a).gaussianPairCovariance (V b) P K
  have hf (a : A) (m : ℕ) : ContDiffAt ℝ m (f a) 0 :=
    ((V a).gaussian_mean_slot_smooth P fallback K hK' m).contDiffAt
  have hg (b : B) (m : ℕ) : ContDiffAt ℝ m (g b) 0 :=
    ((W b).gaussian_mean_slot_smooth P fallback K hK' m).contDiffAt
  have hh (a b : A) (m : ℕ) : ContDiffAt ℝ m (h a b) 0 :=
    ((V a).gaussianPairCovariance_smooth (V b) P K hK' fallback m).contDiffAt
  have he₁ : (fun v => (driftGaussianTerms Q T C v).1) = fun v => ∑ a, f a v :=
    funext fun v => congrArg Prod.fst (gaussian_terms_of_action_family Q T C V W hT fallback v)
  have he₂ : (fun v => (driftGaussianTerms Q T C v).2) =
      fun v => (∑ b, g b v) + (-1 / 2 : ℝ) * ∑ a, ∑ b, h a b v := by
    funext v
    have he := congrArg Prod.snd (gaussian_terms_of_action_family Q T C V W hT fallback v)
    change (driftGaussianTerms Q T C v).2 = (∑ b, g b v) - (∑ a, ∑ b, h a b v) / 2 at he
    rw [he]
    ring
  constructor
  · rw [congrFun he₁ v, he₁, homogeneousSum_sum _ _ _ _ (fun a _ m _ => hf a m)]
    refine sum_congr rfl fun a _ => ?_
    apply action_mean_reconstruct _ (V a) P K hK' fallback v (hV a).2
    intro m hm he
    simp only [mem_insert, mem_singleton]
    have := (hV a).1
    omega
  · rw [congrFun he₂ v, he₂, homogeneousSum_add _ _ _ _
      (fun m _ => ContDiffAt.sum fun b _ => hg b m)
      (fun m _ => contDiffAt_const.mul (ContDiffAt.sum fun a _ =>
        ContDiffAt.sum fun b _ => hh a b m)),
      homogeneousSum_sum _ _ _ _ (fun b _ m _ => hg b m),
      homogeneousSum_const_mul _ _ _ _ (fun m _ =>
        ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => hh a b m),
      homogeneousSum_sum _ _ _ _ (fun a _ m _ => ContDiffAt.sum fun b _ => hh a b m)]
    congr 1
    · refine sum_congr rfl fun b _ => ?_
      apply action_mean_reconstruct _ (W b) P K hK' fallback v (hW b).2
      intro m hm he
      simp only [mem_insert, mem_singleton]
      have := (hW b).1
      omega
    · congr 1
      refine sum_congr rfl fun a _ => ?_
      rw [homogeneousSum_sum _ _ _ _ (fun b _ m _ => hh a b m)]
      refine sum_congr rfl fun b _ => ?_
      apply action_pair_reconstruct _ (V a) (V b) P K hK' fallback v (hV a).2 (hV b).2
      intro m hm he
      simp only [mem_insert, mem_singleton]
      have := (hV a).1
      have := (hV b).1
      omega

end Vertices

end SigmaModel.DriftJetDefects
