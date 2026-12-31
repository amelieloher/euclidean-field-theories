module

public import SigmaModel.Proofs.Tools.JetLe.Algebra
public import SigmaModel.Proofs.Step.NominalFold.Ball

/-! # Gathering preserves weighted budgets up to a fixed factor (L7005–L7021). -/

public section

namespace SigmaModel.CountTransfer

variable {n : ℕ} {G : Type} [AddCommGroup G] {𝕜 : Type} [RCLike 𝕜]

open Classical

private abbrev Key (G : Type) := Finset G × Finset (EdgeOf G)

private noncomputable def ballKeys (T : Periods G) (M : ℕ) (o : G) : Finset (Key G) :=
  (T.ball M o).powerset ×ˢ (T.bondsIn (T.ball M o)).powerset

private noncomputable def ballKey (T : Periods G) (M : ℕ) (o : G) : Key G :=
  (T.ball M o, T.bondsIn (T.ball M o))

private theorem mem_ballKeys {T : Periods G} {M : ℕ} {o : G} {k : Key G} :
    k ∈ ballKeys T M o ↔
      k.1 ⊆ T.ball M o ∧ k.2 ⊆ T.bondsIn (T.ball M o) := by
  simp [ballKeys]

private theorem gather_as_sum (T : Periods G) (M : ℕ) (F : TermFamily 𝕜 n G)
    (o : G) (k : Key G) (q : Config G n) :
    F.gather T M o k.1 k.2 q =
      if k = ballKey T M o then ∑ l ∈ ballKeys T M o, F o l.1 l.2 q
      else if k ∈ ballKeys T M o then 0 else F o k.1 k.2 q := by
  simp only [mem_ballKeys]
  by_cases hk : k = ballKey T M o
  · subst k
    simp [TermFamily.gather, ballKey, ballKeys, Finset.sum_product]
  · have hne : ¬ (k.1 = T.ball M o ∧ k.2 = T.bondsIn (T.ball M o)) := by
      simpa [ballKey, Prod.ext_iff] using hk
    simp [TermFamily.gather, hk, hne]

/-- The gather operator preserves smoothness on the tested graph. -/
theorem gather_smooth {T : Periods G} {r M : ℕ} {u : ℝ} {F : TermFamily 𝕜 n G}
    (hs : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => F o P E (rotateSpins A z q)) 0)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) (m : ℕ) (A : Fin m → G → Skew n) :
    ContDiffAt ℝ r (fun z => F.gather T M o P E (rotateSpins A z q)) 0 := by
  simp_rw [gather_as_sum T M F o (P, E)]
  by_cases hk : (P, E) = ballKey T M o
  · simp only [ite_eq_left hk]
    apply ContDiffAt.sum
    intro l hl
    have he : E = T.bondsIn (T.ball M o) := congrArg Prod.snd hk
    have hEl : l.2 ⊆ E := he ▸ (mem_ballKeys.mp hl).2
    exact hs o l.1 l.2 q (fun e he => hq e (hEl he)) m A
  · simp only [ite_eq_right hk]
    split_ifs
    · exact contDiffAt_const
    · exact hs o P E q hq m A

private noncomputable def gatherBudget (T : Periods G) (M : ℕ)
    (N : G → Key G → ℝ) (o : G) (k : Key G) : ℝ :=
  if k = ballKey T M o then ∑ l ∈ ballKeys T M o, N o l
  else if k ∈ ballKeys T M o then 0 else N o k

private theorem gatherBudget_jet {T : Periods G} {r M : ℕ} {u : ℝ}
    {F : TermFamily 𝕜 n G} (N : G → Key G → ℝ)
    (hN : ∀ o k, T.JetLe r u o k.2 (F o k.1 k.2) (N o k))
    (hs : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => F o P E (rotateSpins A z q)) 0)
    (o : G) (k : Key G) :
    T.JetLe r u o k.2 (F.gather T M o k.1 k.2) (gatherBudget T M N o k) := by
  have he : F.gather T M o k.1 k.2 = fun q =>
      if k = ballKey T M o then ∑ l ∈ ballKeys T M o, F o l.1 l.2 q
      else if k ∈ ballKeys T M o then 0 else F o k.1 k.2 q :=
    funext (gather_as_sum T M F o k)
  rw [he]
  unfold gatherBudget
  by_cases hk : k = ballKey T M o
  · simp only [ite_eq_left hk]
    have hEl (l : Key G) (hl : l ∈ ballKeys T M o) : l.2 ⊆ k.2 := by
      rw [hk]
      exact (mem_ballKeys.mp hl).2
    exact Tools.jetLe_sum _ (fun l hl => Tools.jetLe_mono_set (hN o l) (hEl l hl))
      (fun l hl q hq m A => hs o l.1 l.2 q (fun e he => hq e (hEl l hl he)) m A)
  · simp only [ite_eq_right hk]
    split_ifs
    · exact Tools.jetLe_zero
    · exact hN o k

private theorem gatherBudget_sum {T : Periods G} {M : ℕ} {p B : ℝ} (hp : 0 ≤ p)
    (N : G → Key G → ℝ) (hN : ∀ o k, 0 ≤ N o k)
    (hB : ∀ o (S : Finset (Key G)), ∑ k ∈ S, Real.exp (p * T.load M k.1) * N o k ≤ B)
    (o : G) (S : Finset (Key G)) :
    ∑ k ∈ S, Real.exp (p * T.load M k.1) * gatherBudget T M N o k ≤
      (1 + Real.exp (2 * p)) * B := by
  let w (k : Key G) := Real.exp (p * T.load M k.1)
  let C := ∑ l ∈ ballKeys T M o, N o l
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => hN o _
  have hCB : C ≤ B := (Finset.sum_le_sum fun k _ =>
    le_mul_of_one_le_left (hN o k) (Real.one_le_exp (by positivity))).trans (hB o _)
  have hB0 : 0 ≤ B := hC0.trans hCB
  have hw : w (ballKey T M o) ≤ Real.exp (2 * p) := by
    apply Real.exp_le_exp.mpr
    have h := Tools.ball_load_le_two T M o
    have h' : (T.load M (T.ball M o) : ℝ) ≤ 2 := by exact_mod_cast h
    simpa only [w, ballKey, mul_comm p] using mul_le_mul_of_nonneg_left h' hp
  have hpt (k : Key G) : w k * gatherBudget T M N o k ≤
      w k * N o k + if k = ballKey T M o then w (ballKey T M o) * C else 0 := by
    by_cases hk : k = ballKey T M o
    · simp only [gatherBudget, C, hk, ite_true]
      exact le_add_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) (hN o _))
    · simp only [gatherBudget, ite_eq_right hk, add_zero]
      split_ifs
      · rw [mul_zero]
        exact mul_nonneg (Real.exp_nonneg _) (hN o k)
      · exact le_rfl
  calc
    _ ≤ ∑ k ∈ S, (w k * N o k +
        if k = ballKey T M o then w (ballKey T M o) * C else 0) :=
      Finset.sum_le_sum fun k _ => hpt k
    _ ≤ B + Real.exp (2 * p) * B := by
      rw [Finset.sum_add_distrib]
      apply add_le_add (hB o S)
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact mul_le_mul hw hCB hC0 (Real.exp_nonneg _)
      · positivity
    _ = _ := by ring

/-- Gathering the ball terms costs at most a fixed factor in the anchored weighted budget. -/
theorem gather_normLe [Nonempty (Sph n)] {T : Periods G} {r M : ℕ} {u p B : ℝ}
    (hu : 0 < u) (hp : 0 ≤ p) {F : TermFamily 𝕜 n G}
    (hF : F.NormLe T r M u p B)
    (hs : ∀ o P E q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n),
        ContDiffAt ℝ r (fun z => F o P E (rotateSpins A z q)) 0) :
    (F.gather T M).NormLe T r M u p ((1 + Real.exp (2 * p)) * B) := by
  obtain ⟨N, hN, hB⟩ := hF
  let N' (o : G) (k : Key G) := N o k.1 k.2
  have hN' (o : G) (k : Key G) : 0 ≤ N' o k := by
    let q : Config G n := fun _ => Classical.choice inferInstance
    refine (norm_nonneg _).trans (Tools.jetLe_value (hN o k.1 k.2) hu q ?_)
    intro e he
    simp only [Periods.diff, q, sub_self, norm_zero]
    positivity
  exact ⟨fun o P E => gatherBudget T M N' o (P, E),
    fun o P E => gatherBudget_jet N' (fun o k => hN o k.1 k.2) hs o (P, E),
    gatherBudget_sum hp N' hN' hB⟩

/-- Gathering is additive at each literal coefficient key. -/
theorem gather_sub (T : Periods G) (M : ℕ) (F H : TermFamily 𝕜 n G) :
    (F - H).gather T M = F.gather T M - H.gather T M := by
  funext o P E q
  change (F - H).gather T M o P E q = F.gather T M o P E q - H.gather T M o P E q
  rw [gather_as_sum T M (F - H) o (P, E),
    gather_as_sum T M F o (P, E), gather_as_sum T M H o (P, E)]
  split_ifs
  · change (∑ l ∈ ballKeys T M o, (F o l.1 l.2 q - H o l.1 l.2 q)) =
      (∑ l ∈ ballKeys T M o, F o l.1 l.2 q) - ∑ l ∈ ballKeys T M o, H o l.1 l.2 q
    rw [Finset.sum_sub_distrib]
  · simp
  · rfl

end SigmaModel.CountTransfer
