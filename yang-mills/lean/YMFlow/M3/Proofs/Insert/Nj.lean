module

public import YMFlow.M3.Proofs.Insert.Nh

/-!
# l.insert, helper: the decay clause for `𝒩^χ`

Far (`|z| ≥ 3R`): `χ_R(u) ≠ 0` gives `|u| < 2R`, so `|d| > R`. Near (`|z| ≤ R/2`): by l.polygen `ℳ̇𝒦 = 0`, i.e.
`MK 1 = 0`, the coefficient is the sum with `χ_R - 1`, and `χ_R(u) ≠ 1` gives `|u| > R`, so `|d| > R/2`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3 YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem MK_one (W : LocalTerms N c Cj) (X : Lie N) (hP : (MdotKer X).mul (Kker W X) = 0) :
    Lib.Ward.MK W X (fun _ => 1) = 0 := by
  have h : (MdotKer X).cutoff ptSites linkSites (fun _ => 1) = MdotKer X := by
    funext n s s'
    simp [TKer.cutoff]
  rw [Lib.Ward.MK, h, hP]

theorem tc_frame_zero {S S' : Type} (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (j : ℕ) (s : S) (s' : S')
    (α β : LieIdx N) : taylorCoeff j (fun t => (0 : TKer N S S').frame X dS dS' t s s' α β) = 0 := by
  have h : (fun t => (0 : TKer N S S').frame X dS dS' t s s' α β) = fun _ => 0 := by
    funext t
    simp [TKer.frame, TKer.eval]
  rw [h, YMFlow.Lib.Misc.tc_const]
  split_ifs <;> rfl

theorem cond_of {R a b : ℝ} (k : ℕ) (ha : 0 ≤ a) (hR : 0 ≤ R) (hu : a ≤ 4 * b + 3)
    (hRb : R ≤ 4 * (1 + b)) : (1 + a) ^ 3 ≤ 64 * (1 + b) ^ 3 ∧ R ^ k ≤ 4 ^ k * (1 + b) ^ k := by
  constructor
  · have h : 1 + a ≤ 4 * (1 + b) := by linarith
    calc (1 + a) ^ 3 ≤ (4 * (1 + b)) ^ 3 := pow_le_pow_left₀ (by linarith) h 3
      _ = 64 * (1 + b) ^ 3 := by ring
  · rw [← mul_pow]
    exact pow_le_pow_left₀ hR hRb k

theorem far_cond {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) {z : Dir → ℝ} (hz : 3 * R ≤ enorm4 z)
    (d : Dir → ℝ) (k : ℕ) (hne : chiR χ R (z + d) ≠ 0) :
    (1 + ‖z + d‖) ^ 3 ≤ 64 * (1 + ‖d‖) ^ 3 ∧ R ^ k ≤ 4 ^ k * (1 + ‖d‖) ^ k := by
  have hR0 : 0 < R := by linarith
  have hs : esq (z + d) / R ^ 2 < 4 := by
    by_contra h
    exact hne (hχ.2.2.2 _ (not_lt.1 h))
  have hu : enorm4 (z + d) < 2 * R := by
    have h1 : esq (z + d) < (2 * R) ^ 2 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < R ^ 2)).1 hs
      nlinarith
    rw [Lib.Misc.esq_eq_sq] at h1
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) h1
  have htri : enorm4 z ≤ enorm4 (z + d) + enorm4 d := by
    have := YMFlow.Lib.Taylor.enorm4_add_le (z + d) (-d)
    rwa [add_neg_cancel_right, Lib.Taylor.enorm4_neg] at this
  have hd2 := Lib.Poly.enorm4_le d
  have hun := Lib.Poly.norm_le_enorm4 (z + d)
  exact cond_of k (norm_nonneg _) hR0.le (by linarith) (by linarith)

theorem near_cond {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) {z : Dir → ℝ} (hz : enorm4 z ≤ R / 2)
    (d : Dir → ℝ) (k : ℕ) (hne : chiR χ R (z + d) - 1 ≠ 0) :
    (1 + ‖z + d‖) ^ 3 ≤ 64 * (1 + ‖d‖) ^ 3 ∧ R ^ k ≤ 4 ^ k * (1 + ‖d‖) ^ k := by
  have hR0 : 0 < R := by linarith
  have hs : 1 < esq (z + d) / R ^ 2 := by
    by_contra h
    have h0 : 0 ≤ esq (z + d) / R ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg R)
    exact hne (by rw [chiR, hχ.2.2.1 _ h0 (not_lt.1 h)]; ring)
  have hu : R < enorm4 (z + d) := by
    have h1 : R ^ 2 < esq (z + d) := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < R ^ 2)).1 hs
      linarith
    rw [Lib.Misc.esq_eq_sq] at h1
    exact lt_of_pow_lt_pow_left₀ 2 (Lib.Misc.enorm4_nonneg _) h1
  have htri := YMFlow.Lib.Taylor.enorm4_add_le z d
  have hd2 := Lib.Poly.enorm4_le d
  have hzn := Lib.Poly.norm_le_enorm4 z
  have hun : ‖z + d‖ ≤ ‖z‖ + ‖d‖ := norm_add_le z d
  exact cond_of k (norm_nonneg _) hR0.le (by linarith) (by linarith)

/-- **Rapid decay of `[t^j]𝒩^χ` near and far.** -/
theorem N_decay (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (hP : (MdotKer X).mul (Kker W X) = 0)
    {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) {j : ℕ} (hj : j ≤ 2) (k : ℕ) (x : Pt ℤ) (e'' : Link ℤ)
    (α β : LieIdx N) (hz : enorm4 (ptR x - midpt e'') ≤ R / 2 ∨ 3 * R ≤ enorm4 (ptR x - midpt e'')) :
    |taylorCoeff j (fun t => (NchiKer W χ X R).frame X ptSites linkSites t x e'' α β)| ≤
      384 * (Finset.univ : Finset (LieIdx N)).card * Lib.Ward.KB N * 4 ^ k *
        (∑' e, YMFlow.Lib.Taylor.dom W (Lib.Laplace.eO e''.2) e * (1 + ‖YMFlow.Lib.Misc.dv (Lib.Laplace.eO e''.2) e‖) ^ (k + 4)) * R ^ (-(k : ℝ)) := by
  have hR0 : 0 < R := by linarith
  rw [Lib.Ward.NchiKer_eq]
  simp only [Lib.Ward.frame_neg, Matrix.neg_apply]
  rw [YMFlow.Lib.Misc.tc_neg ((Lib.Taylor.smoothM_frame X _ _ (Lib.Ward.MK W X (chiR χ R)) x e'').at hj α β), abs_neg,
    Lib.Ward.MK_coef W hX (YMFlow.Lib.Misc.chiR_abs hχ R) hj x e'' α β]
  set z := ptR x - midpt e''
  set f := Lib.Laplace.eO e''.2
  change |∑' e, chiR χ R (z + YMFlow.Lib.Misc.dv f e) * Lib.Ward.Tm W X j f e z α β| ≤ _
  rcases hz with hz | hz
  · have h1 : ∑' e, (fun _ => (1 : ℝ)) (z + YMFlow.Lib.Misc.dv f e) * Lib.Ward.Tm W X j f e z α β = 0 := by
      have h := Lib.Ward.MK_coef W hX (ψ := fun _ => 1) (fun _ => by simp) hj x e'' α β
      rw [MK_one W X hP, tc_frame_zero] at h
      exact h.symm
    have hψ : ∀ y, |chiR χ R y - 1| ≤ 1 := fun y => by
      have hs : 0 ≤ esq y / R ^ 2 := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg R)
      have := hχ.2.1 _ hs
      rw [abs_le]; unfold chiR; constructor <;> linarith
    have h2 : ∑' e, chiR χ R (z + YMFlow.Lib.Misc.dv f e) * Lib.Ward.Tm W X j f e z α β =
        ∑' e, (fun y => chiR χ R y - 1) (z + YMFlow.Lib.Misc.dv f e) * Lib.Ward.Tm W X j f e z α β := by
      rw [← sub_zero (∑' e, chiR χ R (z + YMFlow.Lib.Misc.dv f e) * Lib.Ward.Tm W X j f e z α β), ← h1,
        ← Summable.tsum_sub (Lib.Ward.summable_psi_Tm W hX (YMFlow.Lib.Misc.chiR_abs hχ R) hj f z α β)
          (Lib.Ward.summable_psi_Tm W hX (ψ := fun _ => 1) (fun _ => by simp) hj f z α β)]
      exact tsum_congr fun e => by ring
    rw [h2]
    exact Lib.Ward.decay_core W hX hψ hj f z k hR0 (fun e he => near_cond hχ hR hz (YMFlow.Lib.Misc.dv f e) k he) α β
  · exact Lib.Ward.decay_core W hX (YMFlow.Lib.Misc.chiR_abs hχ R) hj f z k hR0 (fun e he => far_cond hχ hR hz (YMFlow.Lib.Misc.dv f e) k he) α β

end YMFlow.M3.Proofs.Insert
