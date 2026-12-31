module

public import SigmaModel.Proofs.Cal.CancelContraction.Weights
public import SigmaModel.Proofs.Cal.CancelContraction.HarmonicReadout
public import SigmaModel.Proofs.Cal.CancelAnalytic.Patch

/-!
# Pass the single-child bounds through the recursion, P2:L4939–4961
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Bg

private theorem weighted_norm_le {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset X) (W : X → ℝ) (hW : ∀ x ∈ A, 0 ≤ W x) (hw : ∑ x ∈ A, W x = 1)
    (F : X → E) {C : ℝ} (hF : ∀ x ∈ A, ‖F x‖ ≤ C) :
    ‖∑ x ∈ A, W x • F x‖ ≤ C := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ A, W x*C := Finset.sum_le_sum fun x hx => by
      rw [norm_smul, Real.norm_of_nonneg (hW x hx)]
      exact mul_le_mul_of_nonneg_left (hF x hx) (hW x hx)
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

private theorem normalized_weighted_sum {X Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : Finset X) (W : X → ℝ) (F : X → Config Y n → E) :
    normalizedExtension (fun q => ∑ x ∈ A, W x • F x q) =
      fun v => ∑ x ∈ A, W x • normalizedExtension (F x) v := by
  funext v
  unfold normalizedExtension
  split_ifs <;> simp

variable {s : Schedule} {hs : s.Valid} {r : Rules} {l m : ℕ} {ε B : ℝ}
    {S : SmoothTests s l} {i₀ i₁ : Fin (s.J+1)} {i : Fin s.J} {mode : Option Bool}
    {child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc}

private theorem child_coeff_constant (y : (s.grid hs true i).Y) (h₀ : i₀ < i.castSucc)
    (h₁ : i.succ ≤ i₁) (hreg : S.Regular hs mode i₀ i₁ m ε B)
    (x z : (s.grid hs true i).X) (hx : x ∈ children s hs mode child i y)
    (hz : z ∈ children s hs mode child i y) :
    S.coeff i.castSucc x = S.coeff i.castSucc z := by
  by_cases hn : mode = none
  · have hA : children s hs mode child i y = {child i y} := ite_eq_left hn
    rw [hA] at hx hz
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hz]
  · have hi : i.castSucc ≤ i₁ := (show i.castSucc ≤ i.succ from Nat.le_succ _).trans h₁
    exact (hreg i.castSucc h₀ hi x).2.2.2.2.1 (by cases mode <;> simp_all) z

/-- A common approximation to the aligned child tensor determines the drift
of the coarse alignment coefficient. -/
private theorem convex_coeff_error (y : (s.grid hs true i).Y)
    (h₀ : i₀ < i.castSucc) (h₁ : i.succ ≤ i₁)
    (hreg : S.Regular hs mode i₀ i₁ m ε B)
    (F : (s.grid hs true i).X → Level s true i.succ → Tensor s.n l) {err : ℝ}
    (e : Sph s.n)
    (he : let W := CalCancelRecursion.weight s hs r.φ mode child i y
      S.f i.succ y (fun _ => e) = ∑ x ∈ children s hs mode child i y, W x • F x (fun _ => e))
    (hW : ∀ x, 0 ≤ CalCancelRecursion.weight s hs r.φ mode child i y x)
    (hW₁ : ∑ x ∈ children s hs mode child i y, CalCancelRecursion.weight s hs r.φ mode child i y x
      = 1)
    (hF : ∀ x ∈ children s hs mode child i y,
      ‖F x (fun _ => e) - S.coeff i.castSucc x • harmonic l (e : Amb s.n)‖ ≤ err) :
    ∀ x ∈ children s hs mode child i y, |S.coeff i.succ y - S.coeff i.castSucc x| ≤ err := by
  classical
  intro x hx
  let A := children s hs mode child i y
  let W := CalCancelRecursion.weight s hs r.φ mode child i y
  let G := harmonic l (e : Amb s.n)
  have ha : i₀ < i.succ := h₀.trans_le (show i.castSucc ≤ i.succ from Nat.le_succ _)
  have h := weighted_norm_le A W (fun z _ => hW z) hW₁
    (fun z => F z (fun _ => e) - S.coeff i.castSucc x • G)
    (fun z hz => child_coeff_constant y h₀ h₁ hreg z x hz hx ▸ hF z hz)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at h
  have hmass : ∑ z ∈ A, W z = 1 := hW₁
  rw [hmass, one_smul] at h
  change ‖(∑ z ∈ A, W z • F z (fun _ => e)) - _‖ ≤ _ at h
  rw [← he, (hreg i.succ ha h₁ y).2.2.2.1 e, ← sub_smul, norm_smul,
    CalCancelAnalytic.norm_harmonic_unit (by have := hs.1; omega), mul_one, Real.norm_eq_abs] at h
  exact h

/-- Convexly average the child derivatives and subtract the coarse harmonic readout.
The equality of the recursion on the closed good patch suffices for the derivative identity. -/
theorem coarse_from_children (y : (s.grid hs true i).Y)
    (h₀ : i₀ < i.castSucc) (h₁ : i.succ ≤ i₁) (hreg : S.Regular hs mode i₀ i₁ m ε B)
    (hε : 0 < ε) (hsmall : 100*m*ε ≤ 1)
    (F : (s.grid hs true i).X → Level s true i.succ → Tensor s.n l)
    {a c₀ C A err : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c₀) (hC : 0 ≤ C) (herr : 0 ≤ err)
    (hH : ∀ e : Sph s.n, ‖fderiv ℝ (harmonic l) (e : Amb s.n)‖ ≤ C)
    (hsmallC : C*err ≤ 1/8)
    (hW : ∀ x, 0 ≤ CalCancelRecursion.weight s hs r.φ mode child i y x)
    (hW₁ : ∑ x ∈ children s hs mode child i y, CalCancelRecursion.weight s hs r.φ mode child i y x
      = 1)
    (hrec : ∀ V, cancelGood i.succ y m ε V →
      S.f i.succ y V = ∑ x ∈ children s hs mode child i y,
        CalCancelRecursion.weight s hs r.φ mode child i y x • F x V)
    (hval : ∀ e : Sph s.n, ∀ x ∈ children s hs mode child i y,
      ‖F x (fun _ => e) - S.coeff i.castSucc x • harmonic l (e : Amb s.n)‖ ≤ err*(a+c₀))
    (hcoeff : ∀ x ∈ children s hs mode child i y, |S.coeff i.castSucc x| ≤ c₀)
    (hder : letI := s.levelNeZero hs true i.succ
      ∀ V, cancelGood i.succ y m ε V →
      ∀ w : s.LevelSite true i.succ → Amb s.n,
      (∀ z, inner ℝ (V z : Amb s.n) (w z) = 0 ∧ ‖w z‖ ≤ 1 + siteDist z y) →
      ∀ x ∈ children s hs mode child i y,
        ContDiffAt ℝ 1 (normalizedExtension (F x)) (ambientConfig V) ∧
        ‖fderiv ℝ (normalizedExtension (F x)) (ambientConfig V) w‖ ≤ 3*a/8+C*(A+1)*c₀) :
    S.derivativeLe hs i.succ y m ε (a/2+(C*(A+2)+1)*c₀) ∧
      ∀ x ∈ children s hs mode child i y, |S.coeff i.succ y-S.coeff i.castSucc x| ≤ err*(a+c₀) := by
  have := s.levelNeZero hs true i.succ
  let A' := children s hs mode child i y
  let W := CalCancelRecursion.weight s hs r.φ mode child i y
  have hn : 2 ≤ s.n := by have := hs.1; omega
  let e : Sph s.n := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  have hconst : cancelGood i.succ y m ε (fun _ => e) :=
    fun b _ _ => by simpa [chord] using (show 0 ≤ 3*ε by positivity)
  have herror := convex_coeff_error y h₀ h₁ hreg F e (hrec _ hconst) hW hW₁ (hval e)
  refine ⟨?_, herror⟩
  have hnemp : A'.Nonempty := by
    by_contra hn
    have hempty := Finset.not_nonempty_iff_eq_empty.1 hn
    have h : ∑ x ∈ A', W x = 1 := hW₁
    rw [hempty, Finset.sum_empty] at h
    exact zero_ne_one h
  obtain ⟨x, hx⟩ := hnemp
  have hb : |S.coeff i.succ y| ≤ c₀ + err*(a+c₀) := by
    have hh := abs_sub_abs_le_abs_sub (S.coeff i.succ y) (S.coeff i.castSucc x)
    linarith [herror x hx, hcoeff x hx]
  intro V hV w hw
  let p := ambientConfig V
  let J := fun V => ∑ z ∈ A', W z • F z V
  have hprev : i.castSucc ≤ i.succ := Nat.le_succ _
  obtain ⟨O, hO, hmem, hOdiff⟩ := (hreg i.succ (h₀.trans_le hprev) h₁ y).2.2.2.2.2.2
  have hct := hOdiff.contDiffAt (hO.mem_nhds (hmem V hV))
  have hJ : ContDiffAt ℝ 1 (normalizedExtension J) p := by
    rw [show normalizedExtension J = _ from normalized_weighted_sum A' W F]
    exact ContDiffAt.sum fun z hz => ((hder V hV w hw z hz).1.const_smul _)
  have hD := derivatives_eq_on_good (hs := hs) hε hsmall _ J V hV hrec hct hJ
  have hDf : ‖fderiv ℝ (normalizedExtension (S.f i.succ y)) p w‖ ≤ 3*a/8+C*(A+1)*c₀ := by
    change fderiv ℝ _ p = _ at hD
    rw [hD, show normalizedExtension J = _ from normalized_weighted_sum A' W F]
    have hj := HasFDerivAt.fun_sum (u := A') fun z hz =>
      (((hder V hV w hw z hz).1.differentiableAt one_ne_zero).hasFDerivAt.const_smul (W z))
    have he := hj.fderiv
    simp only [Pi.smul_apply] at he
    rw [he, sum_apply]
    exact weighted_norm_le A' W (fun z _ => hW z) hW₁ _ (fun z hz => (hder V hV w hw z hz).2)
  let G := fun q : Level s true i.succ => harmonic l (q y : Amb s.n)
  have he : normalizedExtension (S.remainder i.succ y) =
      normalizedExtension (S.f i.succ y) - S.coeff i.succ y • normalizedExtension G := by
    funext v
    simp only [Pi.sub_apply, Pi.smul_apply]
    unfold normalizedExtension SmoothTests.remainder G
    split_ifs <;> simp
  have hG := (harmonic_readout_contDiffAt (l := l) hn V y).differentiableAt one_ne_zero
  have hrem := ((hct.differentiableAt one_ne_zero).hasFDerivAt.sub
    (hG.hasFDerivAt.const_smul (S.coeff i.succ y))).fderiv
  rw [he, hrem, sub_apply, smul_apply, harmonic_readout_deriv hn V y w (fun z => (hw z).1)]
  have hw₁ : ‖w y‖ ≤ 1 := by
    simpa [siteDist] using (hw y).2
  have hread : ‖fderiv ℝ (harmonic l) (V y : Amb s.n) (w y)‖ ≤ C :=
    ((fderiv ℝ (harmonic l) (V y : Amb s.n)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hH (V y)) (norm_nonneg _)).trans
        (mul_le_of_le_one_right hC hw₁))
  have hc' := mul_le_mul hb hread (norm_nonneg _) (add_nonneg hc (by positivity))
  have hz := mul_le_mul_of_nonneg_right hsmallC (add_nonneg ha hc)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  nlinarith only [hDf, hc', hz, hc]

end SigmaModel.CalCancelContraction


