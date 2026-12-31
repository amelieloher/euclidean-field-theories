module

public import SigmaModel.Proofs.Del.SampleJoin.EndpointBudget
public import SigmaModel.Proofs.Del.SampleJoin.LocalBridge
public import SigmaModel.Proofs.Del.SampleJoin.Margins

/-!
# Budgets for the actual endpoint arcs of DelSampleJoin

Choose the allowed coarse errors before the fine derivative and spacing cutoff.
These are the chord, chart and energy budgets for DelLocalIncrement in
P2:L4476–4479 and P2:L4495–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
private theorem ball_mono {o x : Site R R} {r s : ℕ}
    (hrs : r ≤ s) (hx : x ∈ ball o r) : x ∈ ball o s := by
  rw [JoinCutoff.mem_ball_iff] at hx ⊢
  exact hx.trans hrs

theorem endpoint_local_budget {a rad C_R G κ : ℝ} (ha : 1 ≤ a) (har : 2 * a + 10 ≤ rad)
    (hCR : 0 ≤ C_R) (hG : 0 ≤ G) (hκ : 0 < κ) :
    let B₀ := max (2 * (C_R + 2)) (κ ^ 2 + 2 * (1 + 2 * G))
    1 ≤ B₀ ∧ ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ (R : ℕ) [NeZero R], ∀ {h B : ℝ}, 0 < h → h ≤ 1 → 0 ≤ B → B * h ≤ η →
        B * h ≤ h ^ (9 / 10 : ℝ) → 1000 * (rad + 10) / h < R →
      ∀ (t : Tests) (δ c : ℝ) (o : Site R R) (q : Spins R 3) (v : JoinContField),
      0 ≤ c → Ecut t.rate q ≤ c ^ Compact.p → c + 2 * δ ≤ t.τ →
      2 * (C_R + 2) * h ^ (9 / 10 : ℝ) + 2 * δ ≤ min t.τ t.ε →
      Nat.ceil (rad / h) + 2 * t.rcut + 2 ≤ Nat.ceil (100 * (rad + 10) / h) →
      chordWindow o (Nat.ceil (100 * (rad + 10) / h)) (C_R * h ^ (9 / 10 : ℝ)) q →
      JoinContRegular rad v → DerivativeBound rad B v →
      joinContEnergy v (joinContDisk (2 * a + 6)) ≤ G →
      gradDistanceSq (2 * a + 6) v (Del.affineField h o q) ≤ η →
      (∀ x, ‖nodePoint h o x‖ ≤ 2 * a + 6 + 3 * h →
        ‖v (nodePoint h o x) - q x‖ ≤ η) →
      ∃ hnear : ∀ x, ‖nodePoint h o x‖ ≤ a → ‖v (nodePoint h o x) - q x‖ ≤ 1 / 2,
        LocalBridgeBudget t (ball o (Nat.ceil (rad / h))) a B₀ h κ δ o
          (radialBlend h a o q v hnear) ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          chordWindow o (Nat.ceil (100 * (rad + 10) / h))
            (2 * (C_R + 2) * h ^ (9 / 10 : ℝ)) ((radialBlend h a o q v hnear).path s) := by
  let B₀ := max (2 * (C_R + 2)) (κ ^ 2 + 2 * (1 + 2 * G))
  have hB₀ : 1 ≤ B₀ := (by linarith : (1 : ℝ) ≤ 2 * (C_R + 2)).trans (le_max_left _ _)
  obtain ⟨η, hη, hη₁, hbudget⟩ := endpoint_gradient_budget (ρ := 2 * a + 6) hG hκ
  refine ⟨hB₀, η, hη, hη₁, ?_⟩
  intro R _ h B hh hh₁ hB hBh hBpow hside t δ c o q v hc hE hτ hε hW hq hv hv' hEv hgrad hclose
  let W := Nat.ceil (100 * (rad + 10) / h)
  have hnear x (hx : ‖nodePoint h o x‖ ≤ a) : ‖v (nodePoint h o x) - q x‖ ≤ 1 / 2 :=
    (hclose x (hx.trans (by linarith))).trans hη₁
  let b := radialBlend h a o q v hnear
  have hrad : 0 ≤ rad := by linarith
  have hWside : 2 * (W + 1) < R := by
    have hW₀ : (W : ℝ) ≤ 100 * (rad + 10) / h + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hfinal : (2 : ℝ) * (W + 1) < R := by
      apply (mul_lt_mul_iff_left₀ hh).mp
      have h₁ := (le_div_iff₀ hh).mp (show (W : ℝ) ≤ (100 * (rad + 10) + h) / h by
        rw [add_div, div_self hh.ne']; exact hW₀)
      nlinarith only [h₁, (div_lt_iff₀ hh).mp hside, hh₁, hrad]
    exact_mod_cast hfinal
  have hoff (s : ℝ) (hs : s ∈ Set.Icc 0 1) (x : Site R R)
      (hx : x ∉ ball o (Nat.ceil (rad / h))) : q x = b.path s x := by
    have hxa : x ∉ ball o (Nat.ceil (a / h)) :=
      fun h => hx (ball_mono (Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hh.le)) h)
    exact (b.path_of_weight_zero hs (radialBlend_weight_off hh o q v hxa)).symm
  have hch (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
      chordWindow o W (2 * (C_R + 2) * h ^ (9 / 10 : ℝ)) (b.path s) := by
    have hsmall : h ≤ h ^ (9 / 10 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by norm_num : (9 / 10 : ℝ) ≤ 1)
    have hz := radialBlend_chordWindow hh hB hη.le (by positivity) (by linarith)
      hWside o q v hv hv' hnear (fun x hx => hclose x (hx.trans (by linarith))) hq hs
    have hηh : h * η ≤ h :=
      (mul_le_mul_of_nonneg_left hη₁ hh.le).trans (by linarith [hh.le])
    exact fun e he => (hz e he).trans (by nlinarith only [hBpow, hsmall, hηh])
  have hg (s : ℝ) (hs : s ∈ Set.Icc 0 1) :=
    hbudget R hh hh₁ ((div_le_div_of_nonneg_right (by linarith) hh.le).trans_lt hside)
      (by linarith) hB hBh
      o q v hv hv' hEv hgrad hclose hnear s hs
  refine ⟨hnear, ⟨fun x hx => radialBlend_weight_off hh o q v hx, ?_, ?_, ?_, ?_⟩, hch⟩
  · exact fun s hs => marginAt_of_chordWindow hc hE hτ hε (hoff s hs)
      (fun e he => hch s hs e (ball_mono hW he))
  · intro s hs e he
    have hsub : Nat.ceil (100 * (a + 10) / h) ≤ W :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hh.le)
    exact (hch s hs e (ball_mono hsub he)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact fun s hs => (hg s hs).2.trans (le_max_right _ _)
  · exact fun s hs => (hg s hs).1

end SigmaModel.DelSampleJoin


