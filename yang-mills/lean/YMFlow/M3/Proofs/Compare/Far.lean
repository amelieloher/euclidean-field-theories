module

public import YMFlow.M3.Proofs.Compare.Func

/-!
# l.compare: local graphs with a far line (B:744, "the local terms contribute less than every power of `R⁻¹`")

A family of lines `F_R` is *far* (`FarR`) if its coefficients are at most `C R^k (1 + |x| + |y|)^K e^{-c(R - |x-y|)₊}`:
it reaches the displacements below `R` only with an exponentially small weight. A local vertex decays exponentially in
the spread of its slots, so a local graph with one far line and other lines of polynomial growth in `R` is at most
`C R⁻¹` (`far_cg`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ}

/-- The parameters `R ≥ 2`. -/
abbrev RI : Type := {R : ℝ // 2 ≤ R}

/-- **A family of lines far from the diagonal.** -/
@[expose] def FarR {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (F : ℝ → TKer N S S') : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C k : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ n s s' α β,
    |F R n s s' α β| ≤ C * R ^ k * (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ K *
      Real.exp (-(c * max 0 (R - enorm4 (dS.pos s - dS'.pos s'))))

section Decay

variable {S ι : Type} [Fintype ι]

/-- **A far factor in a decaying family**: the decay in the spread pays for the distance `ρ`. -/
theorem DU.far {κ : Type} {dS : SiteData S} {Λ Λ' : κ → ℝ} {P Q : κ → (ι → S × LieIdx N) → T3} (h : DU dS Λ P)
    (hΛ : ∀ i, 0 ≤ Λ i) (hΛ' : ∀ i, 0 ≤ Λ' i) (ρ : κ → ℝ) {c : ℝ} (hc : 0 < c) (x y : ι)
    (hQ : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ i s, n3 (Q i s) ≤ C * Λ' i * (1 + wt dS s) ^ K *
      Real.exp (-(c * max 0 (ρ i - enorm4 (dS.pos (s x).1 - dS.pos (s y).1))))) :
    ∃ c' : ℝ, 0 < c' ∧ DU dS (fun i => Λ i * Λ' i * Real.exp (-(c' * ρ i))) fun i s => P i s * Q i s := by
  obtain ⟨c₀, hc₀, C₀, hC₀, K₀, hb⟩ := h
  obtain ⟨C, hC, K, hq⟩ := hQ
  refine ⟨min c (c₀ / 2), lt_min hc (half_pos hc₀), ⟨c₀ / 2, half_pos hc₀, C₀ * C, mul_nonneg hC₀ hC, K₀ + K,
    fun i s => (n3_mul_le _ _).trans ?_⟩⟩
  set d := enorm4 (dS.pos (s x).1 - dS.pos (s y).1)
  set m := max 0 (ρ i - d)
  set c' := min c (c₀ / 2)
  have hd : d ≤ dia dS s := le_dia dS s x y
  have hm0 : 0 ≤ m := le_max_left _ _
  have hm1 : ρ i - d ≤ m := le_max_right _ _
  have hdia := dia_nonneg dS s
  have hc1 : c' ≤ c := min_le_left _ _
  have hc2 : c' ≤ c₀ / 2 := min_le_right _ _
  have hc'0 : 0 < c' := lt_min hc (half_pos hc₀)
  have hw : 1 ≤ 1 + wt dS s := by linarith [wt_nonneg dS s]
  have hE : Real.exp (-(c₀ * dia dS s)) * Real.exp (-(c * m)) ≤
      Real.exp (-(c' * ρ i)) * Real.exp (-(c₀ / 2 * dia dS s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hc2 hdia, mul_le_mul_of_nonneg_left hc1 hm0]
  calc n3 (P i s) * n3 (Q i s)
      ≤ (C₀ * Λ i * (1 + wt dS s) ^ K₀ * Real.exp (-(c₀ * dia dS s))) *
          (C * Λ' i * (1 + wt dS s) ^ K * Real.exp (-(c * m))) :=
        mul_le_mul (hb i s) (hq i s) (n3_nonneg _) (by have := hΛ i; positivity)
    _ = C₀ * C * Λ i * Λ' i * (1 + wt dS s) ^ (K₀ + K) *
          (Real.exp (-(c₀ * dia dS s)) * Real.exp (-(c * m))) := by rw [pow_add]; ring
    _ ≤ C₀ * C * Λ i * Λ' i * (1 + wt dS s) ^ (K₀ + K) *
          (Real.exp (-(c' * ρ i)) * Real.exp (-(c₀ / 2 * dia dS s))) :=
        mul_le_mul_of_nonneg_left hE (by have := hΛ i; have := hΛ' i; positivity)
    _ = _ := by ring

end Decay

/-- `R^p e^{-cR} ≤ A R⁻¹` for `R ≥ 2`. -/
theorem rpow_exp_le (p : ℝ) {c : ℝ} (hc : 0 < c) : ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 2 ≤ R →
    R ^ p * Real.exp (-(c * R)) ≤ A * R⁻¹ := by
  obtain ⟨A, hA, h⟩ := pow_le_exp (⌈|p| + 1⌉₊) hc
  refine ⟨A, hA, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 : R ^ p * R ≤ (1 + R) ^ ⌈|p| + 1⌉₊ := by
    calc R ^ p * R = R ^ (p + 1) := by rw [Real.rpow_add hR0, Real.rpow_one]
      _ ≤ R ^ ((⌈|p| + 1⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [Nat.le_ceil (|p| + 1), le_abs_self p])
      _ = R ^ ⌈|p| + 1⌉₊ := Real.rpow_natCast _ _
      _ ≤ (1 + R) ^ ⌈|p| + 1⌉₊ := pow_le_pow_left₀ hR0.le (by linarith) _
  have h2 := (h1.trans (h R hR0.le))
  have h3 : R ^ p ≤ A * Real.exp (c * R) * R⁻¹ := by
    rw [le_mul_inv_iff₀ hR0]; exact h2
  calc R ^ p * Real.exp (-(c * R)) ≤ A * Real.exp (c * R) * R⁻¹ * Real.exp (-(c * R)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = A * R⁻¹ * (Real.exp (c * R) * Real.exp (-(c * R))) := by ring
    _ = A * R⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **A local graph with a far line is at most `C R⁻¹`.** -/
theorem far_cg {b : ℕ} (hb : 0 < b) {X : Lie N} {m : ℕ} {V : (Fin (m + 1) → JSlot N) → T3}
    (hV : VOk X (jointSiteSites b) fun _ : Unit => V) {L : ℝ → TKer N JSite JSite}
    (hL : FarR (jointSiteSites b) (jointSiteSites b) L) {Q : ℝ → (Fin (m + 1) → JSlot N) → T3}
    (hQ : ∃ C k : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ s, n3 (Q R s) ≤ C * R ^ k * (1 + wt (jointSiteSites b) s) ^ K)
    (x y a : Fin (m + 1)) :
    ∃ A : ℝ, ∀ R : ℝ, 2 ≤ R → SmC b a w1 (fun s => V s * (lin (L R) ![s x, s y] * Q R s)) ∧
      n3 (CG b a w1 (fun s => V s * (lin (L R) ![s x, s y] * Q R s))) ≤ A * R⁻¹ := by
  obtain ⟨c, hc, CL, kL, hCL, KL, hFL⟩ := hL
  obtain ⟨CQ, kQ, hCQ, KQ, hFQ⟩ := hQ
  obtain ⟨c₀, hc₀, C₀, hC₀, K₀, hV0⟩ := du_of_vok hV (sok_jointSite hb) (finCell_jointSite hb)
  have hR2 : ∀ R : RI, 0 < R.1 := fun R => by linarith [R.2]
  have hP : DU (jointSiteSites b) (fun R : RI => R.1 ^ kQ) fun R s => V s * Q R.1 s := by
    refine ⟨c₀, hc₀, C₀ * CQ, mul_nonneg hC₀ hCQ, K₀ + KQ, fun R s => (n3_mul_le _ _).trans ?_⟩
    have h1 := hV0 () s
    have h2 := hFQ R.1 R.2 s
    have hw : 0 ≤ 1 + wt (jointSiteSites b) s := by linarith [wt_nonneg (jointSiteSites b) s]
    calc n3 (V s) * n3 (Q R.1 s) ≤ (C₀ * 1 * (1 + wt (jointSiteSites b) s) ^ K₀ *
          Real.exp (-(c₀ * dia (jointSiteSites b) s))) * (CQ * R.1 ^ kQ * (1 + wt (jointSiteSites b) s) ^ KQ) :=
          mul_le_mul h1 h2 (n3_nonneg _) (by have := hR2 R; positivity)
      _ = _ := by rw [pow_add]; ring
  have hQL : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ (R : RI) (s : Fin (m + 1) → JSlot N),
      n3 (lin (L R.1) ![s x, s y]) ≤ C * R.1 ^ kL * (1 + wt (jointSiteSites b) s) ^ K *
        Real.exp (-(c * max 0 (R.1 - enorm4 ((jointSiteSites b).pos (s x).1 - (jointSiteSites b).pos (s y).1)))) := by
    refine ⟨3 * CL * 2 ^ KL, by positivity, KL, fun R s => (n3_le_of _ _ fun n => hFL R.1 R.2 n _ _ _ _).trans ?_⟩
    have h1 := le_wt (jointSiteSites b) s x
    have h2 := le_wt (jointSiteSites b) s y
    have h3 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos (s x).1)
    have h4 := YMFlow.Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos (s y).1)
    have h5 : (1 + enorm4 ((jointSiteSites b).pos (s x).1) + enorm4 ((jointSiteSites b).pos (s y).1)) ^ KL ≤
        2 ^ KL * (1 + wt (jointSiteSites b) s) ^ KL := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hCL (Real.rpow_nonneg (hR2 R).le kL))
    have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(c * max 0 (R.1 -
      enorm4 ((jointSiteSites b).pos (s x).1 - (jointSiteSites b).pos (s y).1))))).le
    calc 3 * (CL * R.1 ^ kL * (1 + enorm4 ((jointSiteSites b).pos (s x).1) +
          enorm4 ((jointSiteSites b).pos (s y).1)) ^ KL * Real.exp (-(c * max 0 (R.1 -
            enorm4 ((jointSiteSites b).pos (s x).1 - (jointSiteSites b).pos (s y).1)))))
        ≤ 3 * (CL * R.1 ^ kL * (2 ^ KL * (1 + wt (jointSiteSites b) s) ^ KL) * Real.exp (-(c * max 0 (R.1 -
            enorm4 ((jointSiteSites b).pos (s x).1 - (jointSiteSites b).pos (s y).1))))) := by linarith
      _ = _ := by ring
  obtain ⟨c', hc', hD⟩ := hP.far (fun R => (Real.rpow_nonneg (hR2 R).le kQ)) (fun R => Real.rpow_nonneg (hR2 R).le kL)
    (fun R => R.1) hc x y hQL
  obtain ⟨B, hB⟩ := cell_bdd hb
  obtain ⟨A, hA, hS⟩ := hD.sm (sok_jointSite hb) (finCell_jointSite hb)
    (fun R => by have := hR2 R; positivity) a (q := fun z => sCellPt b z = 0) hB
  obtain ⟨A', hA', hE⟩ := rpow_exp_le (kQ + kL) hc'
  refine ⟨A * A', fun R hR => ?_⟩
  have e : (fun s : Fin (m + 1) → JSlot N => if sCellPt b (s a).1 = 0 then
      w1 (fun r => (s r).1) • (V s * (lin (L R) ![s x, s y] * Q R s)) else 0) =
      fun s => if sCellPt b (s a).1 = 0 then V s * Q R s * lin (L R) ![s x, s y] else 0 := funext fun s => by
    split_ifs
    · rw [w1, one_smul]; ring
    · rfl
  obtain ⟨h1, h2⟩ := hS ⟨R, hR⟩
  have hsm : SmC b a w1 (fun s => V s * (lin (L R) ![s x, s y] * Q R s)) := by
    unfold SmC; rw [e]; exact h1
  refine ⟨hsm, (n3_tsum_le hsm).trans ?_⟩
  rw [tsum_congr fun s => congrArg n3 (congrFun e s)]
  refine h2.trans ?_
  have hR0 : 0 < R := by linarith
  calc A * (R ^ kQ * R ^ kL * Real.exp (-(c' * R))) = A * (R ^ (kQ + kL) * Real.exp (-(c' * R))) := by
        rw [Real.rpow_add hR0]
    _ ≤ A * (A' * R⁻¹) := mul_le_mul_of_nonneg_left (hE R hR) hA
    _ = A * A' * R⁻¹ := by ring

end YMFlow.M3.Proofs.Compare
