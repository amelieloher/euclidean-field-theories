module

public import YMFlow.M1.Proofs.PolyZero.Sums
import YMFlow.Lib.Critical.Critical01
import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# PolyZero, helper: `fineDist` and the sums over fine and coarse links
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.PolyZero

open YMFlow

variable {b : ℕ} {Lc Lf : ℕ+}

theorem exists_fineDist (h : (Lf : ℕ) = b * Lc) {𝒴 : Finset (Pt (Torus Lc))} (hne : 𝒴.Nonempty)
    (e : Link (Torus Lf)) : ∃ y ∈ 𝒴, fineDist h 𝒴 e = pdist e.1 (coarsePt h y) := by
  unfold fineDist
  obtain ⟨a, ha⟩ := Finset.min_of_nonempty (hne.image fun y => pdist e.1 (coarsePt h y))
  have := Finset.mem_of_min ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 this
  exact ⟨y, hy, by rw [ha]; rfl⟩

theorem exp_fineDist_le (h : (Lf : ℕ) = b * Lc) {𝒴 : Finset (Pt (Torus Lc))} (hne : 𝒴.Nonempty)
    {κ : ℝ} (e : Link (Torus Lf)) :
    Real.exp (-κ * (fineDist h 𝒴 e : ℝ)) ≤
      ∑ y ∈ 𝒴, Real.exp (-κ * (pdist e.1 (coarsePt h y) : ℝ)) := by
  obtain ⟨y, hy, hd⟩ := exists_fineDist h hne e
  rw [hd]
  exact Finset.single_le_sum (f := fun y => Real.exp (-κ * (pdist e.1 (coarsePt h y) : ℝ)))
    (fun _ _ => (Real.exp_pos _).le) hy

/-- `Σ_e exp(-κ r_e) ≤ |𝒴| C₀(κ)`. -/
theorem sum_exp_fineDist (h : (Lf : ℕ) = b * Lc) {𝒴 : Finset (Pt (Torus Lc))} (hne : 𝒴.Nonempty)
    (hcard : 𝒴.card ≤ 3) {κ : ℝ} (hκ : 0 < κ) :
    ∑ e : Link (Torus Lf), Real.exp (-κ * (fineDist h 𝒴 e : ℝ)) ≤ 3 * cs κ := by
  calc ∑ e : Link (Torus Lf), Real.exp (-κ * (fineDist h 𝒴 e : ℝ))
      ≤ ∑ e : Link (Torus Lf), ∑ y ∈ 𝒴, Real.exp (-κ * (pdist e.1 (coarsePt h y) : ℝ)) :=
        Finset.sum_le_sum fun e _ => exp_fineDist_le h hne e
    _ = ∑ y ∈ 𝒴, ∑ e : Link (Torus Lf), Real.exp (-κ * (pdist e.1 (coarsePt h y) : ℝ)) :=
        Finset.sum_comm
    _ ≤ ∑ _y ∈ 𝒴, cs κ := Finset.sum_le_sum fun y _ => sum_exp_link hκ _
    _ = 𝒴.card * cs κ := by simp
    _ ≤ 3 * cs κ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (cs_nonneg κ)

/-- The sum over the coarse links, at their fine positions. -/
theorem sum_exp_coarse (h : (Lf : ℕ) = b * Lc) {κ : ℝ} (hκ : 0 < κ) (x : Pt (Torus Lf)) :
    ∑ f : Link (Torus Lc), Real.exp (-κ * (pdist x (coarsePt h f.1) : ℝ)) ≤ cs κ := by
  have hinj : Function.Injective (fun f : Link (Torus Lc) => ((coarsePt h f.1, f.2) : Link (Torus Lf))) := by
    intro f f' hf
    have h1 := congrArg Prod.fst hf
    have h2 := congrArg Prod.snd hf
    exact Prod.ext (Lib.Critical.coarsePt_injective h h1) h2
  have h1 : ∑ f : Link (Torus Lc), Real.exp (-κ * (pdist x (coarsePt h f.1) : ℝ)) =
      ∑ e ∈ (Finset.univ : Finset (Link (Torus Lc))).image
        (fun f : Link (Torus Lc) => ((coarsePt h f.1, f.2) : Link (Torus Lf))),
        Real.exp (-κ * (pdist x e.1 : ℝ)) := by
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
  rw [h1]
  calc _ ≤ ∑ e : Link (Torus Lf), Real.exp (-κ * (pdist x e.1 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (Real.exp_pos _).le
    _ = ∑ e : Link (Torus Lf), Real.exp (-κ * (pdist e.1 x : ℝ)) := by
        simp only [Lib.LatticeSym.pdist_comm x]
    _ ≤ cs κ := sum_exp_link hκ x

/-- Off the near set, `r_e ≥ R - bρ`. -/
theorem fineDist_far (h : (Lf : ℕ) = b * Lc) {𝒴 : Finset (Pt (Torus Lc))} (hne : 𝒴.Nonempty)
    (o : Pt (Torus Lc)) (R ρ : ℝ) (hρ : ∀ y ∈ 𝒴, (pdist y o : ℝ) ≤ ρ) (e : Link (Torus Lf))
    (he : R < (pdist e.1 (coarsePt h o) : ℝ)) : R - b * ρ < (fineDist h 𝒴 e : ℝ) := by
  obtain ⟨y, hy, hd⟩ := exists_fineDist h hne e
  rw [hd]
  exact far_pdist h e.1 y o R ρ he (hρ y hy)

end YMFlow.M1.PolyZero
