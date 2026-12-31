module

public import YMFlow.M2.Proofs.FixedField.S4.Small

/-!
# l.fixedfield, helper: the torus jets converge to the forms `D^kW₀(1)`

For a block average `P` with `P_{0,2} = D²W₀(1)`, `P_{1,3} = D³W₀(1)`, `P_{2,4} = D⁴W₀(1)` and `D¹W₀(1) = 0`, the jets
`D^k(F^L ∘ exp)(0)` at the projected links (`F^L = Φ(U_*^L(·), ·)`, the family at the radii `r₀, r'₀`) converge to
`D^kW₀(1)` for `1 ≤ k ≤ 4` (`jet_lim`): `block_limits`, the symmetry of `D^k𝒢^L(0)` (`symD_eq`), and `D¹𝒢^L(0) = 0`
(`gc_d1` for the family at a small radius, equal near `V = 1`).
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Equiv

open YMFlow.Lib.LatticeSym (iteratedFDeriv_comp_perm)

namespace YMFlow.M2.Proofs.FixedField.S4

open YMFlow S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}
variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj}

theorem symD_eq {Lc : ℕ+} {G : Field (Torus Lc) (Lie N) → ℝ} {k : ℕ} (hG : ContDiffAt ℝ k G 0)
    (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    symD G k es Xs = (k.factorial : ℝ) * iteratedFDeriv ℝ k G 0 (fun i => atLink (projLink Lc (es i)) (Xs i)) := by
  unfold symD
  have h : ∀ σ : Perm (Fin k), iteratedFDeriv ℝ k G 0 (fun i => atLink (projLink Lc (es (σ i))) (Xs (σ i))) =
      iteratedFDeriv ℝ k G 0 (fun i => atLink (projLink Lc (es i)) (Xs i)) := fun σ =>
    iteratedFDeriv_comp_perm k G 0 hG σ (fun i => atLink (projLink Lc (es i)) (Xs i))
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The facts on one torus: smoothness of `𝒢` at `0` and `D¹𝒢(0) = 0`. -/
theorem torus_facts (hN : 0 < N) (H : HaarChart N) {r₀ r'₀ cH₀ : ℝ} (hB₀ : CritField.Body K (W 0) r₀ r'₀)
    (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    {Lc : ℕ+} {Pt : ℕ → Field (Torus Lc) (Lie N) → ℝ} (hTB : IsTorusBlockAverage K W Lc Pt)
    {UT : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)} (hT₀ : CritT K (W 0) Lc r₀ r'₀ cH₀ UT) :
    ContDiffAt ℝ 6 (Gc K W UT) 0 ∧ fderiv ℝ (Gc K W UT) 0 = 0 := by
  obtain ⟨-, c₀T, hc₀T, -, hexp⟩ := hTB
  obtain ⟨δ, C, r, r', cH, Us, hR, hU, hr, hr', hcH, hrδ2, -, hrc, η, hη, heq⟩ :=
    small_family H hB₀ hr₀ hr'₀ hcrit hT₀ one_pos hc₀T
  have hBE : BlockExp K W Lc r Pt := fun B => hexp r hr hrc B 2
  have hrδ : 3 * C * r ≤ δ := by
    have h1 := hR.one_le_C
    have : C * r ≤ C ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
    linarith
  have hg : Gc K W Us =ᶠ[𝓝 0] Gc K W UT := by
    have h := coarse_germ (F := FL K W Us) (F' := FL K W UT) hN hη fun V hV => by
      simp only [FL, heq V hV]
    rwa [coarse_FL, coarse_FL] at h
  refine ⟨(contDiffAt_Gc hN hR hU hrδ hr').congr_of_eventuallyEq hg.symm, ?_⟩
  rw [← hg.fderiv_eq]
  exact gc_d1 hN hR hU hcH hr hr' hrδ2 hBE

/-- **The torus jets converge to `D^kW₀(1)`**, `1 ≤ k ≤ 4`. -/
theorem jet_lim (hN : 0 < N) (H : HaarChart N) {P : ℕ → (l : ℕ) → Form N l} (hP : IsBlockAverage K W P)
    {r₀ r'₀ cH₀ : ℝ} (hB₀ : CritField.Body K (W 0) r₀ r'₀) (hr₀ : 0 < r₀) (hr'₀ : 0 < r'₀)
    (hcrit : ∀ r, 0 < r → r ≤ r₀ → ∃ s, 0 < s ∧ ∀ r', 0 < r' → r' ≤ s → CritField.Body K (W 0) r r')
    (UT : (Lc : ℕ+) → Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N))
    (hT₀ : ∀ Lc, CritT K (W 0) Lc r₀ r'₀ cH₀ (UT Lc))
    (h02 : ∀ es Xs, P 0 2 es Xs = actionForms W 0 2 es Xs) (h13 : ∀ es Xs, P 1 3 es Xs = actionForms W 0 3 es Xs)
    (h24 : ∀ es Xs, P 2 4 es Xs = actionForms W 0 4 es Xs) (hD1 : ∀ es Xs, actionForms W 0 1 es Xs = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (es : Fin k → Link ℤ) (Xs : Fin k → Lie N) :
    Tendsto (fun Lc => jetF (FL K W (UT Lc)) k (fun i => projLink Lc (es i)) Xs) atTop
      (𝓝 (actionForms W 0 k es Xs)) := by
  have hF := fun Lc => torus_facts hN H hB₀ hr₀ hr'₀ hcrit ((hP.choose_spec.1) Lc) (hT₀ Lc)
  have hj : ∀ Lc, jetF (FL K W (UT Lc)) k (fun i => projLink Lc (es i)) Xs =
      iteratedFDeriv ℝ k (Gc K W (UT Lc)) 0 (fun i => atLink (projLink Lc (es i)) (Xs i)) := fun Lc => by
    rw [jetF_FL, dirDeriv_eq_iter ((hF Lc).1.of_le (by exact_mod_cast (by omega : k ≤ 6)))]
  simp only [hj]
  obtain ⟨l2, l3, l4, -⟩ := block_limits hN H hP hB₀ hr₀ hr'₀ hcrit UT hT₀
  have hs : ∀ Lc, (1 / (k.factorial : ℝ)) * symD (Gc K W (UT Lc)) k es Xs =
      iteratedFDeriv ℝ k (Gc K W (UT Lc)) 0 (fun i => atLink (projLink Lc (es i)) (Xs i)) := fun Lc => by
    rw [symD_eq ((hF Lc).1.of_le (by exact_mod_cast (by omega : k ≤ 6)))]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  interval_cases k
  · have h0 : ∀ Lc : ℕ+, iteratedFDeriv ℝ 1 (Gc K W (UT Lc)) 0 (fun i => atLink (projLink Lc (es i)) (Xs i)) = 0 :=
      fun Lc => by rw [iteratedFDeriv_one_apply, (hF Lc).2]; rfl
    simp only [h0, hD1]
    exact tendsto_const_nhds
  · rw [← h02]
    refine (l2 es Xs).congr fun Lc => ?_
    rw [← hs Lc]
    norm_num [Nat.factorial]
  · rw [← h13]
    refine (l3 es Xs).congr fun Lc => ?_
    rw [← hs Lc]
    norm_num [Nat.factorial]
  · rw [← h24]
    refine (l4 es Xs).congr fun Lc => ?_
    rw [← hs Lc]
    norm_num [Nat.factorial]

end YMFlow.M2.Proofs.FixedField.S4
