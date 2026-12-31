module

public import SigmaModel.Defs.Obs.Class
import SigmaModel.Proofs.Obs.Loads.Walk
import Mathlib.Tactic.Linarith

/-! One-spin differences of the anchored smooth summands (LocDerivativeFar, L2886–L2889, L3012). -/

public section

namespace SigmaModel.LocFar

open Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}

omit [Fintype G] in
private theorem jetValue {T : Periods G} {r : ℕ} {u : ℝ} {o : G}
    {Y : Finset (EdgeOf G)} {f : Config G n → ℝ} {N : ℝ}
    (hu : 0 < u) (h : T.JetLe r u o Y f N) {q : Config G n} (hs : ∀ e ∈ Y, ‖T.diff q e‖ < 4 * u) :
    |f q| ≤ N := by
  obtain ⟨a, ha, h⟩ := h
  let A : Fin 0 → G → Skew n := fun j => j.elim0
  have hval := h 0 (Nat.zero_le _) q hs A (fun j => j.elim0)
  have hq (t : Fin 0 → ℝ) : rotateSpins A t q = q := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  have hh : |f q| ≤ a 0 := by
    have hd : (fun t : Fin 0 → ℝ => f (rotateSpins A t q)) = fun _ => f q := funext fun t =>
      congrArg f (hq t)
    simpa [hd, Real.norm_eq_abs] using hval
  refine hh.trans ((Finset.single_le_sum (f := a) (fun m hm => ?_) ?_).trans ha)
  · exact (norm_nonneg _).trans
      (h m (by simpa using hm) q hs (fun _ _ => 0) (by
        intro j x v
        simp
        positivity))
  · simp

omit [Fintype G] in
private theorem shortUpdate {T : Periods G} {u : ℝ} (Y : Finset (EdgeOf G))
    {x : G} (hx : x ∉ T.sites Y) (q : Config G n) (v : Sph n) :
    T.Short u Y (Function.update q x v) ↔ T.Short u Y q := by
  have h (e : EdgeOf G) (he : e ∈ Y) : T.diff (Function.update q x v) e = T.diff q e := by
    have h1 : e.1 ≠ x := fun heq => hx (heq ▸ Finset.mem_union_left _
      (Finset.mem_image_of_mem Prod.fst he))
    have h2 : T.tip e ≠ x := fun heq => hx (heq ▸ Finset.mem_union_right _
      (Finset.mem_image_of_mem T.tip he))
    simp [Periods.diff, Function.update_of_ne h1, Function.update_of_ne h2]
  unfold Periods.Short
  exact forall_congr' fun e => imp_congr_right fun he => by rw [h e he]

/-- A smooth anchored sum changes exponentially little when one spin far from its anchor
is replaced. Both values use their own bond tests. -/
theorem smoothAnchorChange (T : Periods G) {F : TermFamily ℝ n G} {M : ℕ} {u δ : ℝ}
    (hu : 0 < u) (hF : F.IsRegular T 8 M u 64 δ)
    (o x : G) (q : Config G n) (v : Sph n) :
    let f (p : Config G n) := ∑ P, ∑ Y, if T.Short u Y p then F o P Y p else 0
    |f (Function.update q x v) - f q| ≤ 2 * δ * Real.exp (-(T.graphDist o x : ℝ) / M) := by
  obtain ⟨N, hN, hsum⟩ := hF.bound
  let J := fun (P : Finset G) (Y : Finset (EdgeOf G)) (p : Config G n) =>
    if T.Short u Y p then F o P Y p else 0
  have bound (P : Finset G) (Y : Finset (EdgeOf G)) (p : Config G n) : |J P Y p| ≤ N o P Y := by
    unfold J
    split_ifs with h
    · exact jetValue hu (hN o P Y) fun e he => (h e he).trans_lt (by linarith)
    · rw [abs_zero]
      exact (abs_nonneg _).trans (jetValue hu (hN o P Y)
        (q := fun _ => p o) (fun e _ => by simp [Periods.diff, show 0 < 4 * u by positivity]))
  have hdiam (P : Finset G) (Y : Finset (EdgeOf G))
      (h : J P Y (Function.update q x v) - J P Y q ≠ 0) :
      (T.graphDist o x : ℝ) / M ≤ 64 * T.load M P := by
    have hx : x ∈ T.sites Y := by
      by_contra hnot
      have eqF : F o P Y (Function.update q x v) = F o P Y q :=
        hF.isLocal o P Y fun y hy => Function.update_of_ne (a := y) (a' := x)
          (fun he => hnot (he ▸ hy)) _ _
      exact h (by simp [J, shortUpdate Y hnot q v, eqF])
    have hs : ∃ p, F o P Y p ≠ 0 := by
      by_contra! he
      exact h (by simp [J, he])
    obtain ⟨p, hp⟩ := hs
    obtain ⟨ho, hh, -⟩ := hF.supp o P Y (fun he => hp (congrFun he p))
    obtain ⟨hpos, ⟨c, hc, hcov⟩⟩ := ObsLoads.load_eligible (T := T) hF.scale_pos P
    have hdist : T.graphDist o x ≤ M * T.load M P + 2 * M := by
      obtain ⟨i, hi, hio⟩ := hcov o (hh ho)
      obtain ⟨j, hj, hjx⟩ := hcov x (hh hx)
      have hij : T.graphDist (c i) (c j) ≤ M * T.load M P := by
        rcases le_total i j with h | h
        · have := ObsLoads.graphDist_along_le T hc h
          omega
        · rw [ObsLoads.graphDist_symm T (c i)]
          have := ObsLoads.graphDist_along_le T hc h
          omega
      have h1 := ObsLoads.graphDist_triangle T o (c i) x
      have h2 := ObsLoads.graphDist_triangle T (c i) (c j) x
      rw [ObsLoads.graphDist_symm T x (c j)] at hjx
      omega
    have hM : (0 : ℝ) < M := by exact_mod_cast hF.scale_pos
    have h₁ : (1 : ℝ) ≤ T.load M P := by exact_mod_cast hpos
    apply (div_le_iff₀ hM).2
    have hdist' : (T.graphDist o x : ℝ) ≤ M * T.load M P + 2 * M := by exact_mod_cast hdist
    nlinarith
  let R := Real.exp (-(T.graphDist o x : ℝ) / M)
  have term (P : Finset G) (Y : Finset (EdgeOf G)) :
      |J P Y (Function.update q x v) - J P Y q| ≤
        (2 * R) * (Real.exp (64 * T.load M P) * N o P Y) := by
    have hn : 0 ≤ N o P Y := (abs_nonneg _).trans (bound P Y q)
    by_cases h : J P Y (Function.update q x v) - J P Y q = 0
    · rw [h, abs_zero]
      exact mul_nonneg (by dsimp [R]; positivity) (mul_nonneg (Real.exp_pos _).le hn)
    · have he : 1 ≤ R * Real.exp (64 * T.load M P) := by
        dsimp [R]
        rw [← Real.exp_add]
        apply Real.one_le_exp
        rw [neg_div]
        simpa only [sub_eq_add_neg, add_comm] using sub_nonneg.mpr (hdiam P Y h)
      calc
        _ ≤ 2 * N o P Y := (abs_sub _ _).trans
          ((add_le_add (bound P Y _) (bound P Y _)).trans_eq (by ring))
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right he (show 0 ≤ 2 * N o P Y by positivity)
          nlinarith
  change |(∑ P, ∑ Y, J P Y (Function.update q x v)) - ∑ P, ∑ Y, J P Y q| ≤ _
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ P, ∑ Y, |J P Y (Function.update q x v) - J P Y q| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ P, ∑ Y, (2 * R) * (Real.exp (64 * T.load M P) * N o P Y) :=
      Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Y _ => term P Y
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      have hh := hsum o (Finset.univ : Finset (Finset G × Finset (EdgeOf G)))
      simp only [Fintype.sum_prod_type, ← Finset.mul_sum] at hh
      exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * R)).trans_eq (by
        change 2 * R * δ = 2 * δ * R
        ring)

end SigmaModel.LocFar

