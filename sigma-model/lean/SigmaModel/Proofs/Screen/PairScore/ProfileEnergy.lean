module

public import SigmaModel.Proofs.Screen.PairScore.ProfileEdge
public import SigmaModel.Proofs.Screen.PairScore.Dyadic
public import SigmaModel.Proofs.Tools.SphereBasics.Box
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Summing the squared bond differences in L5956, for single and close-translate profiles. -/

public section

namespace SigmaModel.ScreenPairScore

open FormCalc Bg PathGeometry

variable {t w : ℕ}

private theorem profile_bond_dist {X : Finset (Site t w)} {x y : X}
    (h : bondCount (Subtype.val : X → Site t w) x y ≠ 0) :
    siteDist x.val y.val ≤ 1 := by
  by_contra! h'
  apply h
  unfold bondCount
  apply Finset.sum_eq_zero
  intro i _
  have hx : y.val ≠ x.val + step t w i := by
    intro e
    exact h'.not_ge (e ▸ dist_step_le (x.val, i))
  have hy : x.val ≠ y.val + step t w i := by
    intro e
    exact h'.not_ge ((dist_comm x.val y.val).trans_le (e ▸ dist_step_le (y.val, i)))
  simp [hx, hy]

/-- The site contribution to the directed-bond Dirichlet sum. -/
@[expose] noncomputable def dirichletSite (X : Finset (Site t w)) (f : Site t w → ℝ)
    (x : Site t w) : ℝ :=
  if hx : x ∈ X then
    ∑ z : X, bondCount (Subtype.val : X → Site t w) ⟨x,hx⟩ z * (f x - f z)^2
  else 0

theorem sum_dirichletSite (X : Finset (Site t w)) (f : Site t w → ℝ) :
    ∑ x ∈ X, dirichletSite X f x = ∑ x : X, ∑ z : X,
      bondCount (Subtype.val : X → Site t w) x z * (f x - f z)^2 := by
  rw [← Finset.sum_attach X]
  simp [dirichletSite]

theorem dirichletSite_bound (X : Finset (Site t w)) (f : Site t w → ℝ)
    (x : Site t w) (A : ℝ) (_hA : 0 ≤ A)
    (h : ∀ z, siteDist x z ≤ 1 → |f z - f x| ≤ A) :
    dirichletSite X f x ≤ 4*A^2 := by
  unfold dirichletSite
  split
  · rename_i hx
    calc
      _ ≤ ∑ z : X, bondCount (Subtype.val : X → Site t w) ⟨x,hx⟩ z * A^2 := by
        apply Finset.sum_le_sum
        intro z _
        by_cases h' : bondCount (Subtype.val : X → Site t w) ⟨x,hx⟩ z = 0
        · simp [h']
        apply mul_le_mul_of_nonneg_left _ (Tools.bondCount_nonneg _ _ _)
        simpa only [sq_abs, abs_sub_comm] using
          pow_le_pow_left₀ (abs_nonneg _) (h z (profile_bond_dist h')) 2
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Tools.bondCount_row_le_four _ Subtype.val_injective _)
          (sq_nonneg _)
  · positivity

theorem dirichletSite_zero (X : Finset (Site t w)) (f : Site t w → ℝ)
    (x : Site t w) (h : ∀ z, siteDist x z ≤ 1 → f x = f z) :
    dirichletSite X f x = 0 := by
  unfold dirichletSite
  split
  · rename_i hx
    apply Finset.sum_eq_zero
    intro z _
    by_cases h' : bondCount (Subtype.val : X → Site t w) ⟨x,hx⟩ z = 0
    · simp [h']
    · simp [h _ (profile_bond_dist h')]
  · rfl

private theorem log_count {r : ℕ} (hr : 0 < r) {v : ℝ} (hv : 10000 * (r : ℝ) ≤ v)
    (l : ℝ) (hl : l = Real.log (v / (10000 * (r : ℝ)))) (hl₁ : 1 ≤ l) :
    let N := Nat.log 2 (⌈3*v⌉₊ / (16*r))
    (N + 1 : ℝ) ≤ (1 + (1 + Real.log 2500) / Real.log 2) * l := by
  intro N
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hv' : 1 ≤ v := by linarith
  have hceil : (⌈3*v⌉₊ : ℝ) ≤ 4*v := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*v)
    linarith
  have hdiv : 0 < ⌈3*v⌉₊ / (16*r) := by
    apply Nat.div_pos _ (by omega)
    have h := Nat.le_ceil (3*v)
    exact_mod_cast (show (16 : ℝ)*r ≤ ⌈3*v⌉₊ by linarith)
  have hNat : 2^N * (16*r) ≤ ⌈3*v⌉₊ :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 16*r)).mp (Nat.pow_log_le_self 2 hdiv.ne')
  have hreal' : (2 : ℝ)^N * (16*r) ≤ ⌈3*v⌉₊ := by exact_mod_cast hNat
  have hreal := hreal'.trans hceil
  have hratio : (2 : ℝ)^N ≤ v / (4*r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ)^N) hratio
  rw [Real.log_pow, show v/(4*r) = (v/(10000*r))*2500 by ring,
    Real.log_mul (by positivity) (by norm_num), ← hl] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogC : 0 ≤ Real.log 2500 := Real.log_nonneg (by norm_num)
  apply (mul_le_mul_iff_of_pos_right hlog2).mp
  calc
    _ ≤ l + Real.log 2500 + Real.log 2 := by linarith
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl₁) hlogC,
        mul_nonneg (sub_nonneg.mpr hl₁) hlog2.le, hl₁]

/-- Uniform energy bound for the single translate and for a difference of close translates. -/
theorem profile_energy :
    ∀ χ : Amb 2 → ℝ, IsScreenCutoff χ → ∃ K : ℝ, 0 < K ∧
      ∀ (t w S r : ℕ) (a y : Site t w), IsScreenBox t w S → 0 < r →
      ∀ v : ℝ, Real.exp 1 * screenProfileInner r (1/100) ≤ v →
      ∀ f d, IsScreenScoreProfile (square a S) r (screenProfileInner r (1/100)) v χ y f d →
      0 ≤ d ∧
        ∑ x : square a S, ∑ z : square a S, bondCount Subtype.val x z * (f x-f z)^2 ≤ K*d := by
  intro χ hχ
  obtain ⟨C,hC,hprof⟩ := ScreenProfile.proof χ hχ
  let K₁ := 400*C^2*(1+(1+Real.log 2500)/Real.log 2)
  let K₂ := 3200 * 625^2 * C^2
  have hK₁ : 0 ≤ K₁ := by
    dsimp [K₁]
    positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  refine ⟨K₁+K₂+1, by linarith, ?_⟩
  intro t w S r a y hb hr v hv f d hf
  let X := square a S
  let u := screenProfileInner r (1/100)
  let l := screenProfileLog u v
  have hu : u = 10000*(r : ℝ) := by simp [u, screenProfileInner]; ring
  have hu' : 0 < u := by rw [hu]; positivity
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have huv : u ≤ v := (le_mul_of_one_le_left hu'.le (Real.one_le_exp (by norm_num))).trans hv
  have hv' : (10000 : ℝ)*r ≤ v := hu ▸ huv
  have hl : 1 ≤ l := by
    unfold l screenProfileLog
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    exact (le_div_iff₀ hu').2 hv
  obtain ⟨_, hlog, hF, _, _, hone, hzero, hjets⟩ := hprof u v hu' hv
  obtain ⟨ht,hw⟩ := periods_of_margin hb a y hf.1
  let F := screenProfile χ u v
  let R := 16*r
  let M := ⌈3*v⌉₊
  let N := Nat.log 2 (M / R)
  have hR : 0 < R := by dsimp [R]; positivity
  have hN := log_count hr hv' l (by rw [show l = Real.log (v/u) from rfl, hu]) hl
  obtain ⟨_,hfd⟩ := hf
  dsimp only at hfd
  rcases hfd with ⟨rfl,rfl⟩ | ⟨z,hz,rfl,rfl⟩
  · have hed := fun x x' hd => profile_edge_bounds hr hu huv (by linarith : 0 < l) hC.le
      ht hw F hF hone hzero hjets y y x x' hd (by
        have hzero' : liftVec (centeredSite (y-y)) = (0 : Amb 2) := by
          apply PiLp.ext
          intro i
          fin_cases i <;> simp [centeredSite, liftVec]
        rw [hzero', norm_zero]
        positivity)
    let b (k : ℕ) := 4*(2*C/(l*(R*2^k : ℕ)))^2
    have hsupp (x : Site t w) (hx : siteMaxDist y x < R ∨ M < siteMaxDist y x) :
        dirichletSite X (screenProfileAt F y) x = 0 := by
      apply dirichletSite_zero
      intro z hz
      apply ((hed x z hz).1 ?_).1
      rcases hx with hx | hx
      · exact Or.inl hx
      · right
        exact (Nat.le_ceil (3*v)).trans_lt (by exact_mod_cast hx)
    have hle (x : Site t w) (k : ℕ) (hx : R*2^k ≤ siteMaxDist y x)
        (_ : siteMaxDist y x < R*2^(k+1)) : dirichletSite X (screenProfileAt F y) x ≤ b k := by
      apply dirichletSite_bound _ _ _ _ (by positivity)
      intro z hz
      by_cases hf : 3*v < siteMaxDist y x
      · rw [((hed x z hz).1 (Or.inr hf)).1, sub_self, abs_zero]
        positivity
      have hh := (hed x z hz).2 (R*2^k : ℕ) (by
        exact_mod_cast (show 16*r ≤ R*2^k by
          dsimp [R]
          exact Nat.le_mul_of_pos_right _ (by positivity)))
        (by exact_mod_cast hx) (le_of_not_gt hf)
      exact hh.1
    have h := dyadic_shell_sum X y hR _ hsupp b (fun _ => by positivity) hle
    change _ ≤ ∑ k ∈ Finset.range (N+1), 25*(R*2^k : ℕ)^2*b k at h
    have heq (k : ℕ) : 25*(R*2^k : ℕ)^2*b k = 400*C^2/l^2 := by
      dsimp [b]
      push_cast
      field_simp
      ring
    simp_rw [heq] at h
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
    refine ⟨(show 0 ≤ l⁻¹ from inv_nonneg.mpr (by linarith)), ?_⟩
    change (∑ x : X, ∑ z : X, bondCount Subtype.val x z *
      (screenProfileAt F y x - screenProfileAt F y z)^2) ≤ _
    rw [← sum_dirichletSite X]
    refine h.trans ?_
    unfold screenProfileSingleBound
    change _ ≤ (K₁+K₂+1)*l⁻¹
    have h' := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 400*C^2/l^2)
    calc
      _ ≤ K₁ * l⁻¹ := h'.trans_eq (by dsimp [K₁]; field_simp)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · let s := ‖liftVec (centeredSite (z-y))‖
    have hz' : s ≤ 3*(r : ℝ) := by simpa [s, profileAt_eq] using hz
    let g := fun x => screenProfileAt F y x - screenProfileAt F z x
    have hed := fun x x' hd => profile_edge_bounds hr hu huv (by linarith : 0 < l) hC.le
      ht hw F hF hone hzero hjets y z x x' hd hz'
    let b (k : ℕ) := 4*(4*C*s/(l*((R*2^k : ℕ) : ℝ)^2))^2
    have hsupp (x : Site t w) (hx : siteMaxDist y x < R ∨ M < siteMaxDist y x) :
        dirichletSite X g x = 0 := by
      apply dirichletSite_zero
      intro z hz
      apply ((hed x z hz).1 ?_).2
      rcases hx with hx | hx
      · exact Or.inl hx
      · right
        exact (Nat.le_ceil (3*v)).trans_lt (by exact_mod_cast hx)
    have hle (x : Site t w) (k : ℕ) (hx : R*2^k ≤ siteMaxDist y x)
        (_ : siteMaxDist y x < R*2^(k+1)) : dirichletSite X g x ≤ b k := by
      apply dirichletSite_bound _ _ _ _ (by positivity)
      intro z hz
      by_cases hf : 3*v < siteMaxDist y x
      · have h := ((hed x z hz).1 (Or.inr hf)).2
        change g x = g z at h
        rw [h, sub_self, abs_zero]
        positivity
      have hh := (hed x z hz).2 (R*2^k : ℕ) (by
        exact_mod_cast (show 16*r ≤ R*2^k by
          dsimp [R]
          exact Nat.le_mul_of_pos_right _ (by positivity)))
        (by exact_mod_cast hx) (le_of_not_gt hf)
      exact hh.2
    have h := dyadic_shell_sum X y hR _ hsupp b (fun _ => by positivity) hle
    change _ ≤ ∑ k ∈ Finset.range (N+1), 25*(R*2^k : ℕ)^2*b k at h
    have heq (k : ℕ) : 25*(R*2^k : ℕ)^2*b k =
        (1600*C^2*s^2/(l^2*(R : ℝ)^2))*(1/4 : ℝ)^k := by
      dsimp [b]
      push_cast
      rw [show (1/4 : ℝ)^k = (((2 : ℝ)^k)^2)⁻¹ by
        rw [← pow_mul, mul_comm k 2, pow_mul, ← inv_pow]
        norm_num [one_div]]
      field_simp
      ring
    simp_rw [heq, ← Finset.mul_sum] at h
    have hgeo : ∑ k ∈ Finset.range (N+1), (1/4 : ℝ)^k ≤ 2 := by
      have hs := summable_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)
      have h := hs.sum_le_tsum (Finset.range (N+1)) (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
      exact h.trans (by norm_num)
    have hratio : u = 625*(R : ℝ) := by rw [hu]; dsimp [R]; push_cast; ring
    have hd' : screenProfileDiffBound u v (screenProfileAt (fun x => ‖x‖) y z) =
        s^2/(u^2*l^2) := by rw [screenProfileDiffBound, profileAt_eq]
    rw [hd']
    refine ⟨by positivity, ?_⟩
    change (∑ x : X, ∑ z : X, bondCount Subtype.val x z * (g x - g z)^2) ≤ _
    rw [← sum_dirichletSite X]
    refine h.trans ((mul_le_mul_of_nonneg_left hgeo (by positivity)).trans ?_)
    calc
      _ = K₂ * (s^2/(u^2*l^2)) := by
        rw [hratio]
        dsimp [K₂]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end SigmaModel.ScreenPairScore


