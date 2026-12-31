module

public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Proofs.Exp.LogSmooth.Grouping
public import SigmaModel.Proofs.Exp.LogTuples.Jets

/-! Addition, scalar multiplication, sums and products for the rotation jet budgets
of L1074–L1078 and the convergent expansions of L1729–L1741. The series rule uses
LogSmooth.local_rotation_series on finite read sets, and the product rule uses
ExpLogTuples.chart_jet_le and Bg.JetNormMul.proof. -/

public section

namespace SigmaModel.Tools

open Filter
open scoped Classical Topology

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
  {N M : ℝ} {f g : Config G n → 𝕜}

/-- The sum of two terms has the sum of their budgets. -/
theorem jetLe_add (hf : T.JetLe r u o E f N) (hg : T.JetLe r u o E g M)
    (hfs : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0)
    (hgs : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => g (rotateSpins A z q)) 0) :
    T.JetLe r u o E (fun q => f q + g q) (N + M) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun m => a m + b m, by rw [Finset.sum_add_distrib]; exact add_le_add ha hb, ?_⟩
  intro m hm q hq A hA
  have hm' : (m : WithTop ℕ∞) ≤ r := by exact_mod_cast hm
  change ‖iteratedFDeriv ℝ m ((fun z => f (rotateSpins A z q)) +
    fun z => g (rotateSpins A z q)) 0 _‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hfs q hq m A).of_le hm') ((hgs q hq m A).of_le hm')]
  exact (norm_add_le _ _).trans (add_le_add (hfa m hm q hq A hA) (hgb m hm q hq A hA))

/-- Scaling by a nonnegative real scales the budget by the same amount. -/
theorem jetLe_smul {k : ℝ} (hk : 0 ≤ k) (h : T.JetLe r u o E f N)
    (hs : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0) :
    T.JetLe r u o E (fun q => k • f q) (k * N) :=
  LogSmooth.jet_smul hk h hs

/-- An arbitrary real or complex scalar multiplies the budget by its norm. -/
theorem jetLe_const_mul (k : 𝕜) (h : T.JetLe r u o E f N)
    (hs : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0) :
    T.JetLe r u o E (fun q => k * f q) (‖k‖ * N) := by
  obtain ⟨a, ha, hb⟩ := h
  refine ⟨fun m => ‖k‖ * a m, ?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
  · intro m hm q hq A hA
    have hm' : (m : WithTop ℕ∞) ≤ r := by exact_mod_cast hm
    change ‖iteratedFDeriv ℝ m (fun z => k • f (rotateSpins A z q)) 0 _‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hs q hq m A).of_le hm'), smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hb m hm q hq A hA) (norm_nonneg _)

/-- Finite sums preserve the total of the individual budgets. -/
theorem jetLe_sum {J : Type} (s : Finset J) {b : J → ℝ} {f : J → Config G n → 𝕜}
    (hj : ∀ i ∈ s, T.JetLe r u o E (f i) (b i))
    (hs : ∀ i ∈ s, ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n), ContDiffAt ℝ r (fun z => f i (rotateSpins A z q)) 0) :
    T.JetLe r u o E (fun q => ∑ i ∈ s, f i q) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (jetLe_zero (𝕜 := 𝕜) (n := n) (T := T) (r := r)
      (u := u) (o := o) (E := E))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact jetLe_add (hj i (Finset.mem_insert_self _ _))
      (ih (fun j hj' => hj j (Finset.mem_insert_of_mem hj'))
        (fun j hj' => hs j (Finset.mem_insert_of_mem hj')))
      (hs i (Finset.mem_insert_self _ _))
      (fun q hq m A => ContDiffAt.sum fun j hj' => hs j (Finset.mem_insert_of_mem hj') q hq m A)

/-- Summable budgets control the uncut infinite sum on a common finite read set. -/
theorem jetLe_tsum {J : Type} {b : J → ℝ} {f : J → Config G n → 𝕜}
    (hu : 0 < u) (hb : Summable b)
    (hl : ∀ i, DependsOn (f i) (T.sites E : Set G))
    (hs : ∀ i q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n), ContDiffAt ℝ r (fun z => f i (rotateSpins A z q)) 0)
    (hj : ∀ i, T.JetLe r u o E (f i) (b i)) :
    T.JetLe r u o E (fun q => ∑' i, f i q) (∑' i, b i) := by
  by_cases hex : ∃ q : Config G n, ∀ e ∈ E, ‖T.diff q e‖ < 4 * u
  · obtain ⟨q₀, hq₀⟩ := hex
    have hb0 (i : J) : 0 ≤ b i := (norm_nonneg _).trans (jetLe_value (hj i) hu q₀ hq₀)
    obtain ⟨a, ha, hd⟩ := LogSmooth.sum_jets hu hb hb0 hl hs hj
    refine ⟨a, ha, ?_⟩
    intro m hm q hq A hA
    have he : (fun z => if ∀ e ∈ E, ‖T.diff (rotateSpins A z q) e‖ < 4 * u then
        -∑' i, f i (rotateSpins A z q) else 0) =ᶠ[𝓝 0]
        fun z => -∑' i, f i (rotateSpins A z q) := by
      filter_upwards [LogSmooth.rotate_good hu q hq m A] with z hz
      rw [ite_eq_left hz]
    have h := hd m hm q hq A hA
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds] at h
    change ‖iteratedFDeriv ℝ m (-(fun z => ∑' i, f i (rotateSpins A z q))) 0 _‖ ≤ _ at h
    rwa [iteratedFDeriv_neg_apply, neg_apply, norm_neg] at h
  · refine ⟨fun m => if m = 0 then ∑' i, b i else 0, by simp, ?_⟩
    intro m hm q hq
    exact (hex ⟨q, hq⟩).elim

/-- The infinite sum is smooth on the common open jet test region. -/
theorem jetLe_tsum_smooth {J : Type} {b : J → ℝ} {f : J → Config G n → 𝕜}
    (hu : 0 < u) (hb : Summable b)
    (hl : ∀ i, DependsOn (f i) (T.sites E : Set G))
    (hs : ∀ i q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n), ContDiffAt ℝ r (fun z => f i (rotateSpins A z q)) 0)
    (hj : ∀ i, T.JetLe r u o E (f i) (b i))
    (q : Config G n) (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u)
    (m : ℕ) (A : Fin m → G → Skew n) :
    ContDiffAt ℝ r (fun z => ∑' i, f i (rotateSpins A z q)) 0 :=
  (LogSmooth.local_rotation_series hu hb
    (fun i => (norm_nonneg _).trans (jetLe_value (hj i) hu q hq)) hl hs hj q hq m A).1

open Bg ObsJets ExpLogTuples in
/-- Products have a dimension-independent budget with a factor depending only on the order. -/
theorem jetLe_mul (hu : 0 < u)
    (hf : T.JetLe r u o E f N) (hg : T.JetLe r u o E g M)
    (hfs : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => f (rotateSpins A z q)) 0)
    (hgs : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → ∀ m (A : Fin m → G → Skew n),
      ContDiffAt ℝ r (fun z => g (rotateSpins A z q)) 0) :
    T.JetLe r u o E (fun q => f q * g q)
      (((r + 1 : ℝ) ^ (r + 3) * (r.factorial : ℝ)) * N * M) := by
  let C := (r + 1 : ℝ) ^ r * (r.factorial : ℝ) *
    (((r + 1 : ℝ) * N) * ((r + 1 : ℝ) * M))
  refine ⟨fun _ => C, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, C]
    rw [pow_add]
    apply le_of_eq
    ring
  intro m hm q hq A hA
  have hN : 0 ≤ N := (norm_nonneg _).trans (jetLe_value hf hu q hq)
  let K := (r + 1 : ℝ)
  have hK : 1 ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let B : Fin m → G → Skew n := fun i x => K⁻¹ • A i x
  have hB : ∀ i x v, ‖Matrix.toEuclideanLin (B i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist x o : ℝ)) ^ 8 / (m + 1) * ‖v‖ := by
    intro i x v
    simp only [B, Submodule.coe_smul, map_smul, LinearMap.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hK0.le)]
    have hmk : (m + 1 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast Nat.succ_le_succ hm
    calc
      _ ≤ K⁻¹ * (u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hA i x v) (by positivity)
      _ ≤ (m + 1 : ℝ)⁻¹ * (u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hmk) (by positivity)
      _ = _ := by ring
  let F := fun z => f (rotateSpins B z q)
  let H := fun z => g (rotateSpins B z q)
  have hF := chart_jet_le hf hu q hq B (hfs q hq m B) hB
  have hH := chart_jet_le hg hu q hq B (hgs q hq m B) hB
  have hp : jetNorm r (fun z => F z * H z) 0 ≤
      ((r + 1 : ℝ) * N) * ((r + 1 : ℝ) * M) := by
    apply (JetNormMul.proof r F H 0 (hfs q hq m B) (hgs q hq m B)).trans
    exact mul_le_mul (by simpa [F] using hF) (by simpa [H] using hH)
      (JetNormNonneg.proof _ _ _) (by positivity)
  have he : (fun z => F (K • z) * H (K • z)) =
      fun z => f (rotateSpins A z q) * g (rotateSpins A z q) := by
    have hb : (fun i x => K • B i x) = A := by
      funext i x
      simp [B, smul_smul, hK0.ne']
    funext z
    simp only [F, H, ← rotate_scale, hb]
  rw [← he]
  exact (mixed_le_scaled (fun z => F z * H z) K hK hm
    ((hfs q hq m B).mul (hgs q hq m B))).trans (by
      dsimp [C, K]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (r + 1 : ℝ) ^ r * r.factorial))

end SigmaModel.Tools

