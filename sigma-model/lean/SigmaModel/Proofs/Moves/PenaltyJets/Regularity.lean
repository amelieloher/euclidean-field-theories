module

public import SigmaModel.Statements.Moves.Transport
public import SigmaModel.Proofs.Compact.Truncation.Smoothness
public import SigmaModel.Proofs.Moves.PenaltyJets.BondJets
public import SigmaModel.Proofs.Moves.PenaltyJets.Increment

/-!
# CompactPenaltyRegularity (P2:L1186, L1726)

The penalty `d.V` is a nearest-neighbour energy. A jet vanishes unless all its sites are the
ends of one bond, so it has diameter at most one and reads only spins at distance one. The match
increment is exactly zero.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactPenaltyRegularity

variable {R n : ℕ} [NeZero R]

private theorem abs_sum_bondJet_le (d : Tests) (q : Config (Site R R) n) {m : ℕ}
    (I : Fin m → Site R R) (v : Fin m → Amb n) (hv : ∀ i, ‖v i‖ ≤ 1) (i : Fin m) {M : ℝ}
    (hM₀ : 0 ≤ M)
    (hM : ∀ u w : Sph n, ‖iteratedFDeriv ℝ m (bondTerm d n) ((u : Amb n), (w : Amb n))‖ ≤ M) :
    |∑ e : Bond R, bondJet d q e I v| ≤ 4 * M := by
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun e : Bond R => e.1 = I i ∨ e.tip = I i) Finset.univ)
    fun e _ he => by
      rw [Finset.mem_filter, not_and, not_or] at he
      obtain ⟨h₁, h₂⟩ := he (Finset.mem_univ _)
      exact bondJet_eq_zero d q e I v i (Ne.symm h₁) (Ne.symm h₂)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ M fun e _ =>
    abs_bondJet_le d q e I v hv (hM _ _)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_bonds_at_le (I i)) hM₀

/-- A nonzero bond jet forces the differentiated sites to lie within distance one. -/
private theorem diameter_le_one (hR : 3 ≤ R) (e : Bond R) {m : ℕ} (I : Fin m → Site R R)
    (h : ∀ i, I i = e.1 ∨ I i = e.tip) : diameter I ≤ 1 := by
  refine ciSup_le' fun j => ciSup_le' fun k => ?_
  rcases h j with hj | hj <;> rcases h k with hk | hk <;> rw [hj, hk]
  · simp [siteDist]
  · exact (siteDist_tip hR e).le
  · exact siteDist_tip_le e
  · simp [siteDist]

private theorem abs_jet_le (d : Tests) (hδ : 0 < d.δ) (hζ : 0 ≤ d.ζ)
    (q : Config (Site R R) n) {m : ℕ} (hm : 1 ≤ m) (I : Fin m → Site R R) (v : Fin m → Amb n)
    (hv : ∀ i, ‖v i‖ ≤ 1) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u w : Sph n, ‖iteratedFDeriv ℝ m (bondTerm d n) ((u : Amb n), (w : Amb n))‖ ≤ M) :
    |jet (d.V : Config (Site R R) n → ℝ) q I v| ≤ d.ζ * (4 * M) := by
  rw [jet_V d hδ, abs_mul, abs_of_nonneg hζ]
  exact mul_le_mul_of_nonneg_left
    (abs_sum_bondJet_le d q I v hv ⟨0, hm⟩ hM₀ hM) hζ

private theorem jet_eq_zero (hR : 3 ≤ R) (d : Tests) (hδ : 0 < d.δ)
    (q : Config (Site R R) n) {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n)
    (h : 1 < diameter I) : jet (d.V : Config (Site R R) n → ℝ) q I v = 0 := by
  rw [jet_V d hδ, Finset.sum_eq_zero, mul_zero]
  intro e _
  by_cases he : ∀ i, I i = e.1 ∨ I i = e.tip
  · exact absurd (diameter_le_one hR e I he) (not_le.mpr h)
  · obtain ⟨i, hi⟩ := not_forall.mp he
    rw [not_or] at hi
    exact bondJet_eq_zero d q e I v i hi.1 hi.2

/-- A jet only reads the configuration within distance one of any of its sites. -/
private theorem jet_congr (hR : 3 ≤ R) (d : Tests) (hδ : 0 < d.δ)
    (q q' : Config (Site R R) n) {m : ℕ} (I : Fin m → Site R R) (v : Fin m → Amb n)
    (j : Fin m) (h : ∀ x, siteDist x (I j) ≤ 1 → q x = q' x) :
    jet (d.V : Config (Site R R) n → ℝ) q I v = jet (d.V : Config (Site R R) n → ℝ) q' I v := by
  rw [jet_V d hδ, jet_V d hδ]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have self (x : Site R R) : siteDist x x ≤ 1 := by simp [siteDist]
  by_cases he : e.1 = I j ∨ e.tip = I j
  · refine bondJet_congr d e I v (h _ ?_) (h _ ?_) <;> rcases he with he | he <;> rw [← he]
    · exact self _
    · exact (siteDist_tip hR e).le
    · exact siteDist_tip_le e
    · exact self _
  · rw [not_or] at he
    rw [bondJet_eq_zero d q e I v j (Ne.symm he.1) (Ne.symm he.2),
      bondJet_eq_zero d q' e I v j (Ne.symm he.1) (Ne.symm he.2)]

private theorem V_rotate (d : Tests) (a : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) :
    d.V (rotConfig a q) = d.V q := by
  simp [Tests.V, chord, rotConfig, rotSpin, ← map_sub]

private theorem V_increment (hR : 3 ≤ R) (d : Tests) {A A' : Finset (Site R R)} {s : ℕ}
    (hs : 1 ≤ s) (m : Match A A' s) {q₀ q₁ v₀ v₁ : Config (Site R R) n}
    (hq : ∀ x ∉ A, q₀ x = q₁ x) (hv : ∀ x ∉ A', v₀ x = v₁ x) (h₀ : m.agree q₀ v₀)
    (h₁ : m.agree q₁ v₁) : d.V q₁ - d.V q₀ = d.V v₁ - d.V v₀ := by
  unfold Tests.V
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    bond_increment_eq hR (d.B d.δ) hs m hq hv h₀ h₁]

end SigmaModel.CompactPenaltyRegularity

namespace SigmaModel

open CompactPenaltyRegularity

theorem CompactPenaltyRegularity.proof : CompactPenaltyRegularity.Stmt := by
  intro n hn d hd rate hrate
  have hsmooth := CompactTestSmoothness.proof d hd
  obtain ⟨-, -, hζ, -, -, -, -, -, -, -, -, -, -, hδ, -⟩ := hd
  obtain ⟨M, hM₀, hM⟩ := exists_bondTerm_bound d hδ n
  have hA : 0 ≤ d.ζ * (4 * M) := mul_nonneg hζ.le (mul_nonneg (by norm_num) hM₀)
  let C := 2 * (d.ζ * (4 * M)) * Real.exp rate + 1
  have hC : 0 < C := by
    have : 0 ≤ 2 * (d.ζ * (4 * M)) * Real.exp rate :=
      mul_nonneg (mul_nonneg (by norm_num) hA) (Real.exp_nonneg _)
    exact add_pos_of_nonneg_of_pos this one_pos
  have hAC : 2 * (d.ζ * (4 * M)) ≤ C := by
    have h := le_mul_of_one_le_right (mul_nonneg zero_le_two hA) (Real.one_le_exp hrate.le)
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, hC, fun R _ hR => ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · exact ((hsmooth.2 R n hR hn).1).mono fun v hv => ⟨hv.1, Set.mem_univ _⟩
  · exact fun a q _ => V_rotate d a q
  · intro q _ m hm hm4 I v hv
    by_cases hD : diameter I ≤ 1
    · have h := abs_jet_le d hδ hζ.le q hm I v hv hM₀ fun u w => hM u w m hm4
      have he : 1 ≤ Real.exp rate * Real.exp (-rate * diameter I) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        have : (diameter I : ℝ) ≤ 1 := by exact_mod_cast hD
        nlinarith
      calc _ ≤ d.ζ * (4 * M) := h
        _ ≤ 2 * (d.ζ * (4 * M)) * (Real.exp rate * Real.exp (-rate * diameter I)) :=
          (le_mul_of_one_le_left hA one_le_two).trans
            (le_mul_of_one_le_right (mul_nonneg zero_le_two hA) he)
        _ = (2 * (d.ζ * (4 * M)) * Real.exp rate) * Real.exp (-rate * diameter I) := by ring
        _ ≤ C * Real.exp (-rate * diameter I) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)
    · rw [jet_eq_zero hR d hδ q I v (not_le.mp hD), abs_zero]
      exact mul_nonneg hC.le (Real.exp_nonneg _)
  · intro q _ q' _ m hm hm3 I v hv j s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have h := abs_jet_le d hδ hζ.le q hm I v hv hM₀ fun u w => hM u w m (by omega)
      have h' := abs_jet_le d hδ hζ.le q' hm I v hv hM₀ fun u w => hM u w m (by omega)
      rw [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      refine (abs_sub _ _).trans ((add_le_add h h').trans ?_)
      rwa [← two_mul]
    · rw [jet_congr hR d hδ q q' I v j fun x hx => hs x (hx.trans hs0), sub_self, abs_zero]
      exact mul_nonneg hC.le (Real.exp_nonneg _)
  · intro A A' s hs m _ q₀ q₁ v₀ v₁ _ _ _ _ hq hv h₀ h₁
    rw [V_increment hR d hs m hq hv h₀ h₁, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg _)) (Real.exp_nonneg _)

end SigmaModel
