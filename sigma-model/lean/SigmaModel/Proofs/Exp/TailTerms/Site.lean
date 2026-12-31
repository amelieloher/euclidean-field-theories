module

public import SigmaModel.Proofs.Exp.TailTerms.Geometry
public import SigmaModel.Proofs.Exp.TailTerms.Counting
public import SigmaModel.Proofs.Exp.TailTerms.Analytic
public import SigmaModel.Proofs.Obs.Loads.LoadSize

/-!
# Weighted site bounds for displacement pairs (L1636–L1640)

The root count is quadratic in the diameter. The load weight and the remaining
polynomial count use a fixed fraction of the available exponential decay.
-/

public section

namespace SigmaModel.ExpTail

open Classical ObsLoads

private theorem pow_exp (c : ℝ) (hc : 0 < c) (x : ℝ) (hx : 0 ≤ x) :
    x^3 ≤ (6/c^3) * Real.exp (c*x) := by
  have h := Real.pow_div_factorial_le_exp (c*x) (mul_nonneg hc.le hx) 3
  norm_num at h
  have hh : c^3*x^3 ≤ 6*Real.exp (c*x) := by
    have h' := (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mp h
    simpa only [mul_pow,mul_comm] using h'
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0<c^3)]
  nlinarith

theorem site_pair_bound (t c F : ℝ) (ht : 0 ≤ t) (hc : 0 < c) (hF : 0 ≤ F) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
    ∀ (G E : Type) [AddCommGroup G] (T : Periods G) (g : StepGrid), 0 < g.side →
    ∀ (roots : Finset G → Finset E) (parent : E → G),
    (∀ P e, e ∈ roots P ↔ parent e ∈ P) →
    (∀ P, ((roots P).card : ℝ) ≤ F*P.card) →
    ∀ (key : E → Displacements → Finset G),
    (∀ e d, parent e ∈ key e d) →
    (∀ e d, T.Connected (key e d)) →
    (∀ e d, (key e d).card ≤ 8*pairLength d) →
    ∀ M M' : ℕ, M' ≤ M → M ≤ 2*M' →
      R ≤ M' → ∀ A : ℝ, 0 ≤ A →
      SiteLe T M' t (fun p : G × Finset G => wide g T M 20 (insert p.1 p.2))
        (fun p => pairBudget roots key (fun d => A*Real.exp (-c*pairLength d)) p.1 p.2)
        (C * A * (M:ℝ)^2) := by
  obtain ⟨C₀,hC₀,hload⟩ := LoadSize.proof
  let L : ℕ := meshCost 87 + 87 + 1
  let J : ℕ := ⌈C₀*(L:ℝ)⌉₊ + 1
  let R : ℝ := max 1 (32*t*L/c)
  let S : ℝ := ∑' d : Displacements, Real.exp (-(c/4)*pairLength d)
  let D : ℝ := F*(34*J+1)^2 * 8 * Real.exp (t*L) * (6/(c/4)^3)
  have hJ : (C₀*(L:ℝ)) ≤ J := (Nat.le_ceil _).trans (by dsimp [J]; push_cast; linarith)
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D*S,R,mul_nonneg hD hS,le_max_left _ _, ?_⟩
  intro G E _ T g hg roots parent hroots hcard key hk hconn hsize M M' hMM' hM hR A hA y Y hY
  have hM' : 1 ≤ M' := by exact_mod_cast ((le_max_left _ _).trans hR : (1:ℝ) ≤ M')
  have hM₁ : (1:ℝ) ≤ M := by exact_mod_cast hM'.trans hMM'
  have hM₂ : (0:ℝ) < M' := by exact_mod_cast hM'
  let a (d : Displacements) := A * Real.exp (-c*pairLength d)
  let w (P : Finset G) := Real.exp (t*T.load M' (wide g T M 20 P))
  let Q (d : Displacements) := roots (graphBox T y (J*(M'+16*pairLength d)))
  let W (d : Displacements) := Real.exp (t*L) * Real.exp ((c/2)*pairLength d)
  let N (d : Displacements) : ℝ := 8 * pairLength d
  have ha (d : Displacements) : 0 ≤ a d := by dsimp [a]; positivity
  have hs : Summable a := (exp_pair_summable hc).mul_left A
  have hL (e : E) (d : Displacements) :
      (T.load M' (wide g T M 20 (key e d)) : ℝ) ≤ L*(1+16*pairLength d/M') := by
    apply (wide_load T g hM hM' hg (key e d) ⟨parent e,hk e d⟩ (hconn e d)).trans
    have hh : ((key e d).card:ℝ) ≤ 8*pairLength d := by exact_mod_cast hsize e d
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M')
    linarith
  have hW (e : E) (d : Displacements) : w (key e d) ≤ W d := by
    dsimp [w,W]
    rw [← Real.exp_add,Real.exp_le_exp]
    have hr : 32*t*L/c ≤ M' := (le_max_right _ _).trans hR
    have hh : 16*t*L/M' ≤ c/2 := by
      apply (div_le_iff₀ hM₂).mpr
      have := (div_le_iff₀ hc).mp hr
      linarith
    calc
      _ ≤ t*(L*(1+16*(pairLength d:ℝ)/M')) :=
        mul_le_mul_of_nonneg_left (hL e d) ht
      _ = t*L + (16*t*L/M')*pairLength d := by ring
      _ ≤ _ := by gcongr
  have hQ (p : G × Finset G) (hp : p ∈ Y) (e : E) (d : Displacements)
      (he : key e d = p.2) (ho : p.1 ∈ p.2) : e ∈ Q d := by
    have hpy := hY p hp
    change y ∈ wide g T M 20 (insert p.1 p.2) at hpy
    rw [Finset.insert_eq_of_mem ho,← he] at hpy
    have hx := wide_base_mem T g M (key e d) (hk e d)
    have hh := (hload G T M' (wide g T M 20 (key e d)) hM').2.2.2.2 y hpy (parent e) hx
    have hh' := mul_le_mul_of_nonneg_left (hL e d) (show 0 ≤ C₀*(M':ℝ) by positivity)
    apply (hroots _ _).mpr
    apply mem_graphBox
    have hdist : (T.graphDist y (parent e) : ℝ) ≤ (J:ℝ)*(M'+16*pairLength d) := calc
      _ ≤ C₀ * (M':ℝ) * (T.load M' (wide g T M 20 (key e d))) := hh
      _ ≤ C₀ * M' * (L*(1+16*(pairLength d:ℝ)/M')) := hh'
      _ = (C₀*L)*(M'+16*pairLength d) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)
    exact_mod_cast hdist
  have hmajor (d : Displacements) :
      ((Q d).card:ℝ) * (N d * (W d * a d)) ≤
        (D*A*(M:ℝ)^2)*Real.exp (-(c/4)*pairLength d) := by
    have hd : (1:ℝ) ≤ pairLength d := by
      exact_mod_cast pairLength_pos d
    have hcard' := hcard (graphBox T y (J*(M'+16*pairLength d)))
    have hbox : ((graphBox T y (J*(M'+16*pairLength d))).card:ℝ) ≤
        (2*((J:ℝ)*(M'+16*pairLength d))+1)^2 := by
      exact_mod_cast graphBox_card T y (J*(M'+16*pairLength d))
    have hr : 2*(J:ℝ)*(M'+16*pairLength d)+1 ≤ (34*J+1)*M*pairLength d := by
      have hh : (M':ℝ) ≤ M := by exact_mod_cast hMM'
      have h1 : (M':ℝ) ≤ M*pairLength d := hh.trans (le_mul_of_one_le_right (by positivity) hd)
      have h2 : (pairLength d:ℝ) ≤ M*pairLength d := le_mul_of_one_le_left (by positivity) hM₁
      have h3 : (1:ℝ) ≤ M*pairLength d := one_le_mul_of_one_le_of_one_le hM₁ hd
      nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg J),
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg J)]
    rw [← mul_assoc (2:ℝ)] at hbox
    have hq : ((Q d).card:ℝ) ≤ F*((34*J+1)*M*pairLength d)^2 :=
      hcard'.trans (mul_le_mul_of_nonneg_left (hbox.trans (by gcongr)) hF)
    have hp := pow_exp (c/4) (by positivity) (pairLength d) (Nat.cast_nonneg _)
    have hh : F*((34*J+1)*M*pairLength d)^2 *
        (N d*(W d*a d)) =
        F*(34*J+1)^2 * 8 * Real.exp (t*L) * A * M^2 *
          ((pairLength d:ℝ)^3 * Real.exp (-(c/2)*pairLength d)) := by
      dsimp [N,W,a]
      rw [show -(c/2)*(pairLength d:ℝ) = (c/2)*pairLength d + -c*pairLength d by ring,
        Real.exp_add]
      ring
    calc
      _ ≤ F*((34*J+1)*M*pairLength d)^2 * (N d*(W d*a d)) :=
        mul_le_mul_of_nonneg_right hq (by dsimp [N,W]; positivity)
      _ = _ := hh
      _ ≤ _ := by
        dsimp [D]
        have hp' := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-(c/2)*pairLength d)).le
        rw [mul_assoc, ← Real.exp_add,
          show c/4*(pairLength d:ℝ) + -(c/2)*pairLength d = -(c/4)*pairLength d by ring] at hp'
        nlinarith only [mul_le_mul_of_nonneg_left hp'
          (show 0 ≤ F*(34*(J:ℝ)+1)^2 * 8 * Real.exp (t*L) * A * M^2 by positivity)]
  have hsum := ((exp_pair_summable (show 0<c/4 by positivity)).mul_left (D*A*(M:ℝ)^2))
  have hsum' := hsum.of_nonneg_of_le
    (g := fun d => ((Q d).card:ℝ)*(N d*(W d*a d)))
    (fun d => by dsimp [N,W]; positivity) hmajor
  have hb := count_budget roots key a ha hs w (fun _ => (Real.exp_pos _).le) Y Q W N
    (fun _ => by dsimp [W]; positivity) (fun _ => by dsimp [N]; positivity)
    (fun d p e hp _ he ho => hQ p hp e d he ho)
    (fun d p e _ _ he _ => by
      rw [← he]
      refine ⟨hW e d,?_⟩
      dsimp [N]
      exact_mod_cast hsize e d) hsum'
  calc
    _ = ∑ p ∈ Y, w p.2 * pairBudget roots key a p.1 p.2 := by
      apply Finset.sum_congr rfl
      intro p _
      change Real.exp (t*T.load M' (wide g T M 20 (insert p.1 p.2))) *
        pairBudget roots key a p.1 p.2 = w p.2 * pairBudget roots key a p.1 p.2
      by_cases ho : p.1 ∈ p.2
      · rw [Finset.insert_eq_of_mem ho]
      · rw [pairBudget_zero roots key a _ _ (Or.inl ho)]
        simp
    _ ≤ _ := hb
    _ ≤ _ := (hsum'.tsum_le_tsum hmajor hsum).trans_eq (by rw [tsum_mul_left]; ring)

end SigmaModel.ExpTail
