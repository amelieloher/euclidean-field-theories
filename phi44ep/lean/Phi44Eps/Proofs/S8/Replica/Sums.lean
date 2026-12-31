module

public import Phi44Eps.Proofs.S8.Replica.FreeWords
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S8.Replica.Bounds
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The sums `𝒯` for the free state

Paper `paper/phi44eps.tex`, lines 2397–2423. For a word `w` that is odd under the exchange of the two copies, `cluster μ w = ∑_{k,l} E[φ₊(k) φ₋(l) w]`; so `𝒯_{ij}[f] = cluster μ (φ₊(i) φ₋(j) f)`. If `∑_x G(x) < ∞`, the sum converges
absolutely, with a bound that depends only on the length of `w` (`exists_cluster_le`).

* `cluster_translate`, `cluster_flip`: the symmetries.
* `cluster_sq_le`: the inequality of Cauchy and Schwarz of lines 2431–2434.
* `cluster_byParts`: integration by parts, summed over `k` and `l`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ReplicaWords

theorem word_perm {X : Type*} {w v : List (Bool × X)} (h : w.Perm v) (ψ : (X → ℝ) × (X → ℝ)) : word w ψ = word v ψ := (h.map _).prod_eq

theorem mean_perm {X : Type*} (μ : Measure (X → ℝ)) {w v : List (Bool × X)} (h : w.Perm v) : mean μ w = mean μ v :=
  integral_congr_ae (.of_forall fun ψ => word_perm h ψ)

/-- `∑_{k,l} E[φ₊(k) φ₋(l) w]`. -/
@[expose] noncomputable def cluster (μ : Measure Field) (w : List (Bool × Site)) : ℝ := ∑' p : Site × Site, mean μ ((true, p.1) :: (false, p.2) :: w)

/-- `𝒯_{ij}[f]` for a word `f`. -/
theorem replicaSum_eq (μ : Measure Field) (i j : Site) (v : List (Bool × Site)) {f : Field × Field → ℝ} (h : ∀ ψ, f ψ = word v ψ) :
    replicaSum μ i j f = cluster μ ((true, i) :: (false, j) :: v) := by
  refine tsum_congr fun p => integral_congr_ae (.of_forall fun ψ => ?_)
  simp only [word_cons, letter_true, letter_false, h, mul_assoc]

section Free

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

theorem twoPoint_free_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (x : Site) : 0 ≤ twoPoint (freeState g b J 0) x :=
  Sources.pairMoment_freeState_nonneg hgb hJ 0 x

theorem pairMoment_free_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) (x y : Site) :
    pairMoment (freeState g b J 0) x y ≤ ∑' z, twoPoint (freeState g b J 0) z := by
  rw [Sources.pairMoment_freeState_eq hgb hJ]
  exact hχ.le_tsum _ fun z _ => twoPoint_free_nonneg hgb hJ z

theorem hasSum_pairMoment (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) (x : Site) :
    HasSum (fun k => pairMoment (freeState g b J 0) k x) (∑' z, twoPoint (freeState g b J 0) z) := by
  simp only [Sources.pairMoment_freeState_eq hgb hJ]
  exact (Equiv.subLeft x).hasSum_iff.2 hχ.hasSum

private theorem hasSum_reach (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) (W : List Site) :
    HasSum (reach (freeState g b J 0) W) (W.length * ∑' z, twoPoint (freeState g b J 0) z) := by
  induction W with
  | nil =>
    have h : reach (freeState g b J 0) [] = fun _ => 0 := funext fun z => by simp [reach]
    rw [h]
    simp
  | cons x W ih =>
    have h := (hasSum_pairMoment hgb hJ hχ x).add ih
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm (_ * _)]
    exact h.congr_fun fun z => by simp [reach]

/-- **The sums over `k` and `l` converge**, uniformly for all odd words with at most `N` letters (lines 2415–2423). -/
theorem exists_cluster_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) (N : ℕ) :
    ∃ K : ℝ, ∀ w : List (Bool × Site), w.length ≤ N → wordSign w = -1 →
      Summable (fun p : Site × Site => mean (freeState g b J 0) ((true, p.1) :: (false, p.2) :: w)) ∧ cluster (freeState g b J 0) w ≤ K := by
  have hI := (freeStateInequalities g b J hgb hJ).2
  set μ := freeState g b J 0
  set χ := ∑' z, twoPoint μ z
  have hχ0 : 0 ≤ χ := tsum_nonneg fun z => twoPoint_free_nonneg hgb hJ z
  obtain ⟨K, hK, h⟩ := exists_abs_mean_le hI (pairMoment_free_le hgb hJ hχ) N
  refine ⟨K * ((N * χ) * (N * χ)), fun w hw hs => ?_⟩
  have hR := hasSum_reach hgb hJ hχ (w.map Prod.snd)
  have hR0 (z : Site) := reach_nonneg hI.griffiths (w.map Prod.snd) z
  have hP := (hR.mul hR (hR.summable.mul_of_nonneg hR.summable hR0 hR0)).mul_left K
  have hle (p : Site × Site) : mean μ ((true, p.1) :: (false, p.2) :: w) ≤ K * (reach μ (w.map Prod.snd) p.1 * reach μ (w.map Prod.snd) p.2) :=
    (le_abs_self _).trans (h w hw hs p.1 p.2)
  have hsum := Summable.of_nonneg_of_le (fun p => mean_free_nonneg hgb hJ _) hle hP.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hle hP.summable).trans ?_⟩
  rw [hP.tsum_eq, List.length_map]
  have h1 : (w.length : ℝ) * χ ≤ N * χ := mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hχ0
  exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h1 (by positivity) (by positivity)) hK

theorem cluster_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (w : List (Bool × Site)) : 0 ≤ cluster (freeState g b J 0) w :=
  tsum_nonneg fun _ => mean_free_nonneg hgb hJ _

theorem cluster_perm (μ : Measure Field) {w v : List (Bool × Site)} (h : w.Perm v) : cluster μ w = cluster μ v :=
  tsum_congr fun _ => mean_perm μ ((h.cons _).cons _)

theorem cluster_translate (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (a : Site) (w : List (Bool × Site)) :
    cluster (freeState g b J 0) (moveWord (· + a) w) = cluster (freeState g b J 0) w := by
  rw [cluster, ← ((Equiv.addRight a).prodCongr (Equiv.addRight a)).tsum_eq]
  exact tsum_congr fun p => mean_free_translate hgb hJ a ((true, p.1) :: (false, p.2) :: w)

/-- "`φ₊` and `φ₋` are exchangeable" (line 2427). -/
theorem cluster_flip (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (w : List (Bool × Site)) :
    cluster (freeState g b J 0) (w.map fun u => (!u.1, u.2)) = cluster (freeState g b J 0) w := by
  rw [cluster, ← (Equiv.prodComm Site Site).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [mean_perm _ (List.Perm.swap _ _ _)]
  exact mean_free_flip hgb hJ ((true, p.1) :: (false, p.2) :: w)

/-- **The inequality of Cauchy and Schwarz** for the positive functional `𝒯` (lines 2431–2434). -/
theorem cluster_sq_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) (o : Site) (w : List (Bool × Site))
    (hs : wordSign w = -1) :
    cluster (freeState g b J 0) ((true, o) :: (true, o) :: w) ^ 2 ≤
      cluster (freeState g b J 0) w * cluster (freeState g b J 0) ((true, o) :: (true, o) :: (true, o) :: (true, o) :: w) := by
  obtain ⟨K, hK⟩ := exists_cluster_le hgb hJ hχ (w.length + 4)
  set u : Bool × Site := (true, o) with hu
  have hsgn (v : List (Bool × Site)) : wordSign (u :: v) = wordSign v := by simp [wordSign, sgn, hu]
  have s0 := (hK w (by omega) hs).1
  have s2 := (hK (u :: u :: w) (by simp) (by rw [hsgn, hsgn, hs])).1
  have s4 := (hK (u :: u :: u :: u :: w) (by simp) (by rw [hsgn, hsgn, hsgn, hsgn, hs])).1
  have key (t : ℝ) : 0 ≤ cluster (freeState g b J 0) w * (t * t) + -2 * cluster (freeState g b J 0) (u :: u :: w) * t +
      cluster (freeState g b J 0) (u :: u :: u :: u :: w) := by
    have h1 : HasSum _ _ := (s4.hasSum.sub (s2.hasSum.mul_left (2 * t))).add (s0.hasSum.mul_left (t ^ 2))
    refine (h1.nonneg fun p => ?_).trans_eq ?_
    · have h2 := mean_free_quadratic_nonneg hgb hJ ((true, p.1) :: (false, p.2) :: w) o t
      have p2 : (u :: u :: (true, p.1) :: (false, p.2) :: w).Perm ((true, p.1) :: (false, p.2) :: u :: u :: w) :=
        List.perm_append_comm_assoc [u, u] [(true, p.1), (false, p.2)] w
      have p4 : (u :: u :: u :: u :: (true, p.1) :: (false, p.2) :: w).Perm ((true, p.1) :: (false, p.2) :: u :: u :: u :: u :: w) :=
        List.perm_append_comm_assoc [u, u, u, u] [(true, p.1), (false, p.2)] w
      rwa [mean_perm _ p2, mean_perm _ p4] at h2
    · simp only [cluster]
      ring
  have h := discrim_le_zero key
  rw [discrim] at h
  linarith

/-- **Integration by parts, summed over `k` and `l`** (lines 2407–2414). The first sum on the right contains the derivatives of the letters `φ₊(k)`, `φ₋(l)` and of `v`. -/
theorem cluster_byParts (hgb : IsFerroParam g b) (ht : g < ⊤) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) (τ : Bool) (j : Site)
    (v : List (Bool × Site)) (hs : sgn τ * wordSign v = -1) :
    Summable (fun m => J (j - m) * cluster (freeState g b J 0) ((τ, m) :: v)) ∧
    HasSum (fun p : Site × Site => ((dropLetter τ j ((true, p.1) :: (false, p.2) :: v)).map (mean (freeState g b J 0))).sum)
      (g.toReal / 2 * (cluster (freeState g b J 0) ((τ, j) :: (τ, j) :: (τ, j) :: v) + 3 * cluster (freeState g b J 0) ((τ, j) :: (!τ, j) :: (!τ, j) :: v)) -
        ∑' m, J (j - m) * cluster (freeState g b J 0) ((τ, m) :: v)) := by
  obtain ⟨K, hK⟩ := exists_cluster_le hgb hJ hχ (v.length + 3)
  have hsgn (u : Bool × Site) (w : List (Bool × Site)) : wordSign (u :: w) = sgn u.1 * wordSign w := by simp [wordSign]
  have hsq := sgn_mul_self τ
  have hsq' := sgn_mul_self (!τ)
  have s1 := (hK ((τ, j) :: (τ, j) :: (τ, j) :: v) (by simp) (by simp only [hsgn]; linear_combination hs + sgn τ * wordSign v * hsq)).1
  have s2 := (hK ((τ, j) :: (!τ, j) :: (!τ, j) :: v) (by simp) (by simp only [hsgn]; linear_combination hs + sgn τ * wordSign v * hsq')).1
  have s3 (m : Site) := hK ((τ, m) :: v) (by simp) (by rw [hsgn]; exact hs)
  set μ := freeState g b J 0
  have hJs : Summable fun m => |J (j - m)| := ((Equiv.subLeft j).summable_iff (f := fun z => |J z|)).2 hJ.2.2.abs
  have hbound (m : Site) : ‖J (j - m) * cluster μ ((τ, m) :: v)‖ ≤ |J (j - m)| * K := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cluster_nonneg hgb hJ _)]
    exact mul_le_mul_of_nonneg_left (s3 m).2 (abs_nonneg _)
  -- the triple sum
  let F : Site × Site × Site → ℝ := fun q => J (j - q.1) * mean μ ((true, q.2.1) :: (false, q.2.2) :: (τ, q.1) :: v)
  have hF : Summable F := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun m => ((s3 m).1.mul_left (J (j - m))).norm, ?_⟩)
    refine Summable.of_nonneg_of_le (fun m => tsum_nonneg fun _ => norm_nonneg _) (fun m => ?_) (hJs.mul_right K)
    have h1 : ∑' p : Site × Site, ‖F (m, p)‖ = |J (j - m)| * cluster μ ((τ, m) :: v) := by
      rw [cluster, ← tsum_mul_left]
      exact tsum_congr fun p => by rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mean_free_nonneg hgb hJ _)]
    rw [h1]
    exact mul_le_mul_of_nonneg_left (s3 m).2 (abs_nonneg _)
  have hF1 : ∑' q, F q = ∑' m, J (j - m) * cluster μ ((τ, m) :: v) := by
    rw [hF.tsum_prod]
    exact tsum_congr fun m => by simp only [F, cluster, tsum_mul_left]
  have hF2 : HasSum (fun p : Site × Site => ∑' m, J (j - m) * mean μ ((τ, m) :: (true, p.1) :: (false, p.2) :: v)) (∑' m, J (j - m) * cluster μ ((τ, m) :: v)) := by
    rw [← hF1, ← (Equiv.prodComm (Site × Site) Site).tsum_eq]
    have h1 := (Equiv.prodComm (Site × Site) Site).summable_iff.2 hF
    refine (h1.hasSum.prod_fiberwise fun p => (h1.prod_factor p).hasSum).congr_fun fun p => tsum_congr fun m => ?_
    exact congrArg _ (mean_perm μ (List.perm_append_comm_assoc [(τ, m)] [(true, p.1), (false, p.2)] v))
  refine ⟨Summable.of_norm_bounded (hJs.mul_right K) hbound, ?_⟩
  refine (((s1.hasSum.add (s2.hasSum.mul_left 3)).mul_left (g.toReal / 2)).sub hF2).congr_fun fun p => ?_
  have h := (mean_free_byParts hgb ht hJ (pairMoment_free_le hgb hJ hχ) τ j ((true, p.1) :: (false, p.2) :: v)).2
  have p3 (x y z : Bool × Site) : (x :: y :: z :: (true, p.1) :: (false, p.2) :: v).Perm ((true, p.1) :: (false, p.2) :: x :: y :: z :: v) :=
    List.perm_append_comm_assoc [x, y, z] [(true, p.1), (false, p.2)] v
  rw [mean_perm _ (p3 _ _ _), mean_perm _ (p3 _ _ _)] at h
  linarith

end Free

end Phi44Eps.Proofs.ReplicaWords
