module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Proofs.TwoVertices.Taylor
public import YMFlow.M3.Proofs.TwoVertices.Quad
public import YMFlow.M3.Proofs.TwoVertices.Calc
public import YMFlow.M3.Proofs.TwoVertices.Vertex
import YMFlow.Lib.Gaussian.Gaussian04
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc15
import YMFlow.Lib.Poly.Poly03
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Taylor.Taylor06
import YMFlow.Lib.Taylor.Taylor08
import YMFlow.Lib.Taylor.Taylor17
import YMFlow.Lib.Taylor.Taylor19

/-!
# l.twovertices, helper: the lines

The raw coefficient of `t^n` of a line is `lineModel κ F n = Σ_{i≤n} κ^i Σ_γ (A_i)_{αγ} F_{n-i,γ}` with `κ = kU(m,m')`
and `F` the coefficients in transport frames; the frame coefficients of the leads (`lineLead`, `lineLeadR`,
`lineLead2`) are the lead functions. Quadruple bounds: for `kU` (the mixed difference is `½(u₀u'₁ - u'₀u₁)`), for a
smooth function at `x + u - u'`, `x + u`, `x - u'`, `x` (`Calc`), and for `lineModel`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-! ## The raw coefficients of a line -/

/-- `Σ_{i≤n} κ^i Σ_γ (A_i)_{αγ} F_{n-i,γ}`. -/
def lineModel (X : Lie N) (κ : ℝ) (F : ℕ → LieIdx N → ℝ) (n : ℕ) (α : LieIdx N) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), κ ^ i * ∑ γ, Lib.Misc.Am X i α γ * F (n - i) γ

theorem raw_line (X : Lie N) {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (n : Fin 3)
    (s : S) (s' : S') (α β : LieIdx N) :
    K n s s' α β = lineModel X (Lib.Misc.kU (dS.pos s) (dS'.pos s'))
      (fun j γ => taylorCoeff j (fun t => K.frame X dS dS' t s s' γ β)) n α := by
  rw [raw_eq_frame X dS dS' K n s s']
  simp only [lineModel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Lib.Taylor.tcM_Scaling]

/-- The frame coefficients of `ofFrame` of a polynomial. -/
theorem tc_frame_poly (X : Lie N) {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (c : S → S' → ℝ)
    (M : Fin 3 → S → S' → LieEnd N) (s : S) (s' : S') (j : Fin 3) (γ β : LieIdx N) :
    taylorCoeff j (fun t => (TKer.ofFrame X dS dS' (fun t s s' => c s s' • ∑ i : Fin 3, (t ^ (i : ℕ)) • M i s s')).frame
      X dS dS' t s s' γ β) = c s s' * M j s s' γ β := by
  have hS : Lib.Taylor.SmM (fun t => c s s' • ∑ i : Fin 3, (t ^ (i : ℕ)) • M i s s') := fun a e => by
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  have h := congrFun (congrFun (Lib.Taylor.tcM_frame_ofFrame X dS dS' (fun t s s' => c s s' • ∑ i : Fin 3, (t ^ (i : ℕ)) •
    M i s s') s s' hS j) γ) β
  simp only [Lib.Taylor.tcM_Scaling] at h
  rw [h]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Lib.Taylor.taylorCoeff_const_mul]
  congr 1
  rw [Lib.Taylor.taylorCoeff_sum (f := fun (i : Fin 3) (t : ℝ) => t ^ (i : ℕ) * M i s s' γ β) _ (fun i => by fun_prop)
    (by omega)]
  rw [Finset.sum_eq_single j]
  · rw [Lib.Taylor.taylorCoeff_pow_mul, if_pos rfl]
  · intro i _ hi
    have : (j : ℕ) ≠ i := fun h => hi (Fin.ext h).symm
    rw [Lib.Taylor.taylorCoeff_pow_mul, if_neg this]
  · simp

theorem tc_frame_lineLead (X : Lie N) (f : Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N →
    (Dir → ℝ) → ℝ) (R : ℝ) (s s' : JSite) (j : Fin 3) (γ β : LieIdx N) :
    taylorCoeff j (fun t => (TwoVertices.lineLead b X f R).frame X (jointSiteSites b) (jointSiteSites b) t s s' γ β) =
      sLen b s * f (sDir s) R j (sType b s') γ β ((jointSiteSites b).pos s - (jointSiteSites b).pos s') :=
  tc_frame_poly X _ _ (fun s _ => sLen b s)
    (fun j s s' α β => f (sDir s) R j (sType b s') α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s'))
    s s' j γ β

theorem tc_frame_lineLeadR (X : Lie N) (f : Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N →
    (Dir → ℝ) → ℝ) (R : ℝ) (s s' : JSite) (j : Fin 3) (γ β : LieIdx N) :
    taylorCoeff j (fun t => (TwoVertices.lineLeadR b X f R).frame X (jointSiteSites b) (jointSiteSites b) t s s' γ β) =
      sLen b s' * f (sDir s') R j (sType b s) γ β ((jointSiteSites b).pos s - (jointSiteSites b).pos s') :=
  tc_frame_poly X _ _ (fun _ s' => sLen b s')
    (fun j s s' α β => f (sDir s') R j (sType b s) α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s'))
    s s' j γ β

theorem tc_frame_lineLead2 (X : Lie N) (f : Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N →
    (Dir → ℝ) → ℝ) (R : ℝ) (s s' : JSite) (j : Fin 3) (γ β : LieIdx N) :
    taylorCoeff j (fun t => (TwoVertices.lineLead2 b X f R).frame X (jointSiteSites b) (jointSiteSites b) t s s' γ β) =
      (sLen b s * sLen b s') *
        f (sDir s) (sDir s') R j γ β ((jointSiteSites b).pos s - (jointSiteSites b).pos s') :=
  tc_frame_poly X _ _ (fun s s' => sLen b s * sLen b s')
    (fun j s s' α β => f (sDir s) (sDir s') R j α β ((jointSiteSites b).pos s - (jointSiteSites b).pos s'))
    s s' j γ β

/-- The frame coefficient of `F` is that of `F - G` plus that of `G`. -/
theorem tc_frame_split (X : Lie N) {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (F G : TKer N S S') (s : S)
    (s' : S') (j : Fin 3) (γ β : LieIdx N) :
    taylorCoeff j (fun t => F.frame X dS dS' t s s' γ β) =
      taylorCoeff j (fun t => (F - G).frame X dS dS' t s s' γ β) +
        taylorCoeff j (fun t => G.frame X dS dS' t s s' γ β) := by
  have e : (fun t => F.frame X dS dS' t s s' γ β) =
      fun t => (F - G).frame X dS dS' t s s' γ β + G.frame X dS dS' t s s' γ β := by
    funext t
    rw [Lib.Gaussian.frame_sub]
    simp
  rw [e, Lib.Taylor.taylorCoeff_add (Lib.Taylor.smM_frame X dS dS' (F - G) s s' γ β) (Lib.Taylor.smM_frame X dS dS' G s s' γ β) (by omega)]

/-! ## Quadruples of `kU`, of smooth functions and of the line model -/

theorem QB.pow {A ε a₁₁ a₁₀ a₀₁ a₀₀ : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (h : QB A ε a₁₁ a₁₀ a₀₁ a₀₀) (i : ℕ) :
    QB (9 ^ i * A ^ i) ε (a₁₁ ^ i) (a₁₀ ^ i) (a₀₁ ^ i) (a₀₀ ^ i) := by
  induction i with
  | zero => simpa using QB.self hε (a := 1) (A := 1) (by simp)
  | succ i ih =>
    have := QB.mul hε hε1 ih h
    simp only [pow_succ]
    convert this using 1
    ring

/-- A quantity present only with the first offset: `(a, a, 0, 0)`. -/
theorem QB.small1 {A ε a : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (h : |a| ≤ A * ε) : QB A ε a a 0 0 :=
  ⟨by simpa using hA, by simpa using h, by simpa using mul_nonneg hA hε, by simp; positivity⟩

/-- `(a, 0, a, 0)`. -/
theorem QB.small2 {A ε a : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (h : |a| ≤ A * ε) : QB A ε a 0 a 0 :=
  ⟨by simpa using hA, by simpa using mul_nonneg hA hε, by simpa using h, by simp; positivity⟩

/-- `(a, 0, 0, 0)`. -/
theorem QB.small12 {A ε a : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (h : |a| ≤ A * ε ^ 2) : QB A ε a 0 0 0 :=
  ⟨by simpa using hA, by simpa using mul_nonneg hA hε, by simpa using mul_nonneg hA hε, by simpa using h⟩

/-- **Quadruples of `kU`**: offsets `u` at the first point and `u'` at the second. -/
theorem QB_kU {p u p' u' : Dir → ℝ} {R ρ D : ℝ} (hR : 1 ≤ R) (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hp : enorm4 p + enorm4 p' ≤ ρ * R * (1 + D)) (hu : enorm4 u ≤ D) (hu' : enorm4 u' ≤ D) :
    QB ((ρ + 2) ^ 2 * (1 + D) ^ 2 * R ^ 2) R⁻¹ (Lib.Misc.kU (p + u) (p' + u')) (Lib.Misc.kU (p + u) p') (Lib.Misc.kU p (p' + u')) (Lib.Misc.kU p p') := by
  have hR0 : 0 < R := by linarith
  set r := enorm4 p + enorm4 p'
  have hr0 : 0 ≤ r := add_nonneg (Lib.Misc.enorm4_nonneg _) (Lib.Misc.enorm4_nonneg _)
  have a0 : |p 0 + p' 0| ≤ r := (abs_add_le _ _).trans (add_le_add (Lib.Misc.abs_le_enorm4 p 0) (Lib.Misc.abs_le_enorm4 p' 0))
  have a1 : |p' 1 - p 1| ≤ r := (abs_sub _ _).trans (by
    have := add_le_add (Lib.Misc.abs_le_enorm4 p' 1) (Lib.Misc.abs_le_enorm4 p 1); linarith)
  have u0 := (Lib.Misc.abs_le_enorm4 u 0).trans hu
  have u1 := (Lib.Misc.abs_le_enorm4 u 1).trans hu
  have v0 := (Lib.Misc.abs_le_enorm4 u' 0).trans hu'
  have v1 := (Lib.Misc.abs_le_enorm4 u' 1).trans hu'
  have hE : r + D ≤ (ρ + 1) * R * (1 + D) := by nlinarith
  have hRR : ∀ x : ℝ, x * R ^ 2 * R⁻¹ = x * R := fun x => by field_simp
  have hRR2 : ∀ x : ℝ, x * R ^ 2 * R⁻¹ ^ 2 = x := fun x => by field_simp
  have hA0 : 0 ≤ (ρ + 2) ^ 2 * (1 + D) ^ 2 := by positivity
  have hkey : r * D + D * (r + D) ≤ 2 * ((ρ + 2) ^ 2 * (1 + D) ^ 2 * R) := by
    have h1 : r * D ≤ (ρ + 1) * R * (1 + D) * (1 + D) :=
      mul_le_mul (by linarith) (by linarith) hD (by positivity)
    have h2 : D * (r + D) ≤ (1 + D) * ((ρ + 1) * R * (1 + D)) := mul_le_mul (by linarith) hE (by linarith) (by linarith)
    have h3 : (ρ + 1) * R * (1 + D) * (1 + D) ≤ (ρ + 2) ^ 2 * (1 + D) ^ 2 * R := by
      have : (ρ + 1) ≤ (ρ + 2) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ R * (1 + D) ^ 2)
      nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : Lib.Misc.kU p p' = (1 / 2 : ℝ) * ((p 0 + p' 0) * (p' 1 - p 1)) := by simp only [Lib.Misc.kU]; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_mul_le_of a0 a1
    have h4 : r * r ≤ (ρ * R * (1 + D)) * (ρ * R * (1 + D)) := mul_le_mul hp hp hr0 (by positivity)
    have h5 : (ρ * R * (1 + D)) * (ρ * R * (1 + D)) ≤ (ρ + 2) ^ 2 * (1 + D) ^ 2 * R ^ 2 := by
      have : ρ ^ 2 ≤ (ρ + 2) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (1 + D) ^ 2 * R ^ 2)
      nlinarith
    nlinarith [abs_nonneg ((p 0 + p' 0) * (p' 1 - p 1))]
  · have e : Lib.Misc.kU (p + u) p' - Lib.Misc.kU p p' = (1 / 2 : ℝ) * (u 0 * (p' 1 - p 1 - u 1) - (p 0 + p' 0) * u 1) := by
      simp only [Lib.Misc.kU, Pi.add_apply]; ring
    rw [e, hRR, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have b1 : |p' 1 - p 1 - u 1| ≤ r + D := (abs_sub _ _).trans (add_le_add a1 u1)
    have := abs_sub (u 0 * (p' 1 - p 1 - u 1)) ((p 0 + p' 0) * u 1)
    have := abs_mul_le_of u0 b1
    have := abs_mul_le_of a0 u1
    nlinarith
  · have e : Lib.Misc.kU p (p' + u') - Lib.Misc.kU p p' = (1 / 2 : ℝ) * (u' 0 * (p' 1 + u' 1 - p 1) + (p 0 + p' 0) * u' 1) := by
      simp only [Lib.Misc.kU, Pi.add_apply]; ring
    rw [e, hRR, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have b1 : |p' 1 + u' 1 - p 1| ≤ r + D := by
      have : p' 1 + u' 1 - p 1 = (p' 1 - p 1) + u' 1 := by ring
      rw [this]; exact (abs_add_le _ _).trans (add_le_add a1 v1)
    have := abs_add_le (u' 0 * (p' 1 + u' 1 - p 1)) ((p 0 + p' 0) * u' 1)
    have := abs_mul_le_of v0 b1
    have := abs_mul_le_of a0 v1
    nlinarith
  · have e : Lib.Misc.kU (p + u) (p' + u') - Lib.Misc.kU (p + u) p' - Lib.Misc.kU p (p' + u') + Lib.Misc.kU p p' =
        (1 / 2 : ℝ) * (u 0 * u' 1 - u' 0 * u 1) := by
      simp only [Lib.Misc.kU, Pi.add_apply]; ring
    rw [e, hRR2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_sub (u 0 * u' 1) (u' 0 * u 1)
    have := abs_mul_le_of u0 v1
    have := abs_mul_le_of v0 u1
    have h1 : D * D ≤ (1 + D) ^ 2 := by
      have : (1 + D) ^ 2 = D * D + (2 * D + 1) := by ring
      linarith
    have h2 : (1 : ℝ) ≤ (ρ + 2) ^ 2 := by
      have : (ρ + 2) ^ 2 = ρ * ρ + 4 * ρ + 4 := by ring
      linarith [mul_nonneg hρ hρ]
    have h3 : 1 * (1 + D) ^ 2 ≤ (ρ + 2) ^ 2 * (1 + D) ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith

/-- **Quadruples of a smooth function** at `x + u - u'`, `x + u`, `x - u'`, `x`, with `‖D^qF‖ ≤ M R^{-q}` on the
annulus `R/4 ≤ |z| ≤ 4R`. -/
theorem QB_fun {F : (Dir → ℝ) → ℝ} {x u u' : Dir → ℝ} {R M D : ℝ} (hR : 0 < R) (hx1 : 3 * R / 8 ≤ enorm4 x)
    (hx2 : enorm4 x ≤ 7 * R / 2) (hD : 0 ≤ D) (hu : enorm4 u ≤ D) (hu' : enorm4 u' ≤ D) (hDR : 2 * D ≤ R / 8)
    (hF : ∀ z, R / 4 ≤ enorm4 z → enorm4 z ≤ 4 * R →
      ContDiffAt ℝ ∞ F z ∧ ∀ q : ℕ, q ≤ 2 → ‖iteratedFDeriv ℝ q F z‖ ≤ M * R ^ (-(q : ℝ))) :
    QB (6 * M * (1 + D) ^ 2) R⁻¹ (F (x + (u - u'))) (F (x + u)) (F (x + -u')) (F x) := by
  have hseg : ∀ v, enorm4 v ≤ R / 8 → ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ q : ℕ, q ≤ 2 →
      ContDiffAt ℝ ∞ F (x + θ • v) ∧ ‖iteratedFDeriv ℝ q F (x + θ • v)‖ ≤ M * R ^ (-(q : ℝ)) := by
    intro v hv θ hθ q hq
    obtain ⟨h1, h2⟩ := seg_annulus hx1 hx2 hv hθ
    exact ⟨(hF _ h1 h2).1, (hF _ h1 h2).2 q hq⟩
  have hx0 : R / 4 ≤ enorm4 x ∧ enorm4 x ≤ 4 * R := by
    have := seg_annulus (v := 0) hx1 hx2 (by simp [enorm4, esq]; positivity) (θ := 0) (by simp)
    simpa using this
  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans ((hF x hx0.1 hx0.2).2 0 (by norm_num))
    simpa using this
  have hu8 : enorm4 u ≤ R / 8 := by linarith
  have hu'8 : enorm4 (-u') ≤ R / 8 := by rw [Lib.Taylor.enorm4_neg]; linarith
  have huu : enorm4 (u - u') ≤ 2 * D := (enorm4_sub_le u u').trans (by linarith)
  have huu8 : enorm4 (u - u') ≤ R / 8 := by linarith
  have hR1 : R ^ (-(1 : ℕ) : ℝ) = R⁻¹ := by simp [Real.rpow_neg_one]
  have hR2 : R ^ (-(2 : ℕ) : ℝ) = R⁻¹ ^ 2 := by
    rw [Real.rpow_neg hR.le]; simp [inv_pow]
  have hE : 1 ≤ (1 + D) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (hF x hx0.1 hx0.2).2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    simp only [CharP.cast_eq_zero, neg_zero, Real.rpow_zero, mul_one] at this
    nlinarith
  · have := diff1_le (F := F) (x := x) (v := u) (M := M * R⁻¹) fun θ hθ => by
      have := hseg u hu8 θ hθ 1 (by norm_num)
      rwa [hR1] at this
    have hn := (Lib.Poly.norm_le_enorm4 u).trans hu
    have : M * R⁻¹ * ‖u‖ ≤ M * R⁻¹ * D := mul_le_mul_of_nonneg_left hn (by positivity)
    have : M * R⁻¹ * D ≤ 6 * M * (1 + D) ^ 2 * R⁻¹ := by
      have : D ≤ 6 * (1 + D) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ M * R⁻¹)
      linarith
    linarith
  · have := diff1_le (F := F) (x := x) (v := -u') (M := M * R⁻¹) fun θ hθ => by
      have := hseg (-u') hu'8 θ hθ 1 (by norm_num)
      rwa [hR1] at this
    have hn : ‖-u'‖ ≤ D := by rw [norm_neg]; exact (Lib.Poly.norm_le_enorm4 u').trans hu'
    have : M * R⁻¹ * ‖-u'‖ ≤ M * R⁻¹ * D := mul_le_mul_of_nonneg_left hn (by positivity)
    have : M * R⁻¹ * D ≤ 6 * M * (1 + D) ^ 2 * R⁻¹ := by
      have : D ≤ 6 * (1 + D) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ M * R⁻¹)
      linarith
    linarith
  · have := mixed_le (F := F) (x := x) (u := u) (u' := u') (M := M * R⁻¹ ^ 2) fun v hv θ hθ => by
      have hv8 : enorm4 v ≤ R / 8 := by
        rcases hv with rfl | rfl | rfl
        · exact huu8
        · exact hu8
        · exact hu'8
      have := hseg v hv8 θ hθ 2 (by norm_num)
      rwa [hR2] at this
    have n1 : ‖u - u'‖ ≤ 2 * D := (Lib.Poly.norm_le_enorm4 _).trans huu
    have n2 : ‖u‖ ≤ D := (Lib.Poly.norm_le_enorm4 _).trans hu
    have n3 : ‖u'‖ ≤ D := (Lib.Poly.norm_le_enorm4 _).trans hu'
    have hs : ‖u - u'‖ ^ 2 + ‖u‖ ^ 2 + ‖u'‖ ^ 2 ≤ 6 * (1 + D) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) n1 2
      have := pow_le_pow_left₀ (norm_nonneg _) n2 2
      have := pow_le_pow_left₀ (norm_nonneg _) n3 2
      nlinarith
    have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ M * R⁻¹ ^ 2)
    nlinarith

/-- A bound for `lineModel`. -/
def KLm (X : Lie N) : ℝ := 3 * 9 ^ 3 * Fintype.card (LieIdx N) * BX X

/-- **Quadruples of the line model.** -/
theorem QB.lineModel (X : Lie N) {ε ρ Kκ A : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ : 0 ≤ ρ) (hK : 0 ≤ Kκ)
    {κ₁₁ κ₁₀ κ₀₁ κ₀₀ : ℝ} (hκ : QB (Kκ * ρ) ε κ₁₁ κ₁₀ κ₀₁ κ₀₀) {F₁₁ F₁₀ F₀₁ F₀₀ : ℕ → LieIdx N → ℝ}
    (hF : ∀ j : ℕ, j ≤ 2 → ∀ γ, QB (A * ρ ^ j) ε (F₁₁ j γ) (F₁₀ j γ) (F₀₁ j γ) (F₀₀ j γ)) (n : ℕ) (hn : n ≤ 2)
    (α : LieIdx N) :
    QB (KLm X * (1 + Kκ) ^ 2 * A * ρ ^ n) ε (lineModel X κ₁₁ F₁₁ n α) (lineModel X κ₁₀ F₁₀ n α)
      (lineModel X κ₀₁ F₀₁ n α) (lineModel X κ₀₀ F₀₀ n α) := by
  have hA : 0 ≤ A := by simpa using (hF 0 (by norm_num) α).nonneg
  have hB := BX_pos X
  have hterm : ∀ i ∈ Finset.range (n + 1), QB (9 ^ 3 * Fintype.card (LieIdx N) * BX X * (1 + Kκ) ^ 2 * A * ρ ^ n) ε
      (κ₁₁ ^ i * ∑ γ, Lib.Misc.Am X i α γ * F₁₁ (n - i) γ) (κ₁₀ ^ i * ∑ γ, Lib.Misc.Am X i α γ * F₁₀ (n - i) γ)
      (κ₀₁ ^ i * ∑ γ, Lib.Misc.Am X i α γ * F₀₁ (n - i) γ) (κ₀₀ ^ i * ∑ γ, Lib.Misc.Am X i α γ * F₀₀ (n - i) γ) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hp := QB.pow hε hε1 hκ i
    have hs := QB.sum Finset.univ hε fun γ (_ : γ ∈ Finset.univ) =>
      (hF (n - i) (by omega) γ).const_mul (Lib.Misc.Am X i α γ)
    have hs' : QB (Fintype.card (LieIdx N) * (BX X * (A * ρ ^ (n - i)))) ε (∑ γ, Lib.Misc.Am X i α γ * F₁₁ (n - i) γ)
        (∑ γ, Lib.Misc.Am X i α γ * F₁₀ (n - i) γ) (∑ γ, Lib.Misc.Am X i α γ * F₀₁ (n - i) γ) (∑ γ, Lib.Misc.Am X i α γ * F₀₀ (n - i) γ) := by
      refine hs.mono hε ?_
      have : ∀ γ, |Lib.Misc.Am X i α γ| * (A * ρ ^ (n - i)) ≤ BX X * (A * ρ ^ (n - i)) := fun γ =>
        mul_le_mul_of_nonneg_right (by simpa using abs_Am_le X ⟨i, by omega⟩ α γ) (by positivity)
      refine (Finset.sum_le_sum fun γ _ => this γ).trans ?_
      simp
    refine (QB.mul hε hε1 hp hs').mono hε ?_
    have hKi : Kκ ^ i ≤ (1 + Kκ) ^ 2 := (pow_le_pow_left₀ hK (by linarith) i).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
    have h9 : (9 : ℝ) ^ i ≤ 9 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hρn : ρ ^ i * ρ ^ (n - i) = ρ ^ n := by rw [← pow_add]; congr 1; omega
    have e : 9 * (9 ^ i * (Kκ * ρ) ^ i) * (Fintype.card (LieIdx N) * (BX X * (A * ρ ^ (n - i)))) =
        9 * 9 ^ i * Kκ ^ i * (Fintype.card (LieIdx N) * BX X * A * ρ ^ n) := by
      rw [mul_pow, ← hρn]; ring
    rw [e]
    have hc : 0 ≤ (Fintype.card (LieIdx N) : ℝ) * BX X * A * ρ ^ n := by positivity
    calc 9 * 9 ^ i * Kκ ^ i * ((Fintype.card (LieIdx N) : ℝ) * BX X * A * ρ ^ n)
        ≤ 9 * 9 ^ 2 * (1 + Kκ) ^ 2 * ((Fintype.card (LieIdx N) : ℝ) * BX X * A * ρ ^ n) := by
          gcongr
      _ = _ := by ring
  have := QB.sum (Finset.range (n + 1)) hε hterm
  refine this.mono hε ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, KLm]
  have hn' : ((n + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : n + 1 ≤ 3)
  have hc : 0 ≤ 9 ^ 3 * (Fintype.card (LieIdx N) : ℝ) * BX X * (1 + Kκ) ^ 2 * A * ρ ^ n := by positivity
  nlinarith

end YMFlow.M3.Proofs.TwoVertices
