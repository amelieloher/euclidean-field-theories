module

public import KPZ.Statements.SHF.JunctionStarts
import KPZ.Proofs.SHF.Junction.MultiActive
import KPZ.Proofs.SHF.Junction.MultiSplit
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Corollary 3.3(i) of the SHF paper: the formula for the ratio

Proof of `KPZ.SHF.Starts.partFormula.Stmt` (`paper-shf/sections/03-junction.tex`, Corollary
3.3(i), (e.bul.cond)): for `ω = δ_x ⊗ δ_y`, `I = [r, t]` and `J₀ = [s, s + ς]`,
`Ξ = 𝒵_{r,t}(x,y) / (𝒵_{r,s} •_ς 𝒵_{s+ς,t})(x,y)` almost surely.

Both masses are kernels divided by `p_{t-r}(y-x)`. The active set `I ∖ J₀` agrees up to two points
with `I'' = [r, s] ∪ [s+ς, t]`, so its kernel is that of `I''`; Chapman–Kolmogorov at `s`
(`Foundations.chapmanKolmogorov`, for fixed `(x, y)`, almost surely) splits it into
`∫ 𝒵_{r,s}(x,z) K^{I''}_{s,t}(z,y) dz`, and on `[s, t]` the set `I''` is `[s+ς, t]` up to a point,
so that `K^{I''}_{s,t}(z,y) = ∫ p_ς(z'-z) 𝒵_{s+ς,t}(z',y) dz'` at every sample point
(`multi_kernel_split`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

/-- Two sets that differ by a null set. -/
private theorem starts_ae_eq_of_diff {S S' : Set ℝ} {N : Set ℝ} (hN : volume N = 0)
    (h₁ : S \ S' ⊆ N) (h₂ : S' \ S ⊆ N) : S =ᵐ[volume] S' := by
  rw [ae_eq_set]
  exact ⟨measure_mono_null h₁ hN, measure_mono_null h₂ hN⟩

private theorem starts_pair_null (a b : ℝ) : volume ({a, b} : Set ℝ) = 0 :=
  (Set.toFinite _).measure_zero _

/-- **Corollary 3.3(i)**, the formula. -/
public theorem junction_starts_partFormula : Starts.partFormula.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ ς r s t hς hrs hst x y
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := hξ.measurable_uncurry
  have hrt : r < t := by linarith
  set I'' : Set ℝ := Icc r s ∪ Icc (s + ς) t with hI''
  have hI''m : MeasurableSet I'' := measurableSet_Icc.union measurableSet_Icc
  have hI'm : MeasurableSet (Icc r t \ Icc s (s + ς)) := measurableSet_Icc.diff measurableSet_Icc
  -- the traces of the active sets
  have htr₁ : (Icc r t \ Icc s (s + ς)) ∩ Icc r t =ᵐ[volume] I'' ∩ Icc r t := by
    refine starts_ae_eq_of_diff (starts_pair_null s (s + ς)) (fun u hu => ?_) (fun u hu => ?_)
    · simp only [hI'', Set.mem_sdiff, mem_inter_iff, mem_union, mem_Icc] at hu
      exfalso
      obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, -⟩, h₄⟩ := hu
      by_cases ha : u ≤ s
      · exact h₄ ⟨Or.inl ⟨h₁, ha⟩, h₁, h₂⟩
      · by_cases hb : s + ς ≤ u
        · exact h₄ ⟨Or.inr ⟨hb, h₂⟩, h₁, h₂⟩
        · exact h₃ ⟨(not_le.1 ha).le, (not_le.1 hb).le⟩
    · simp only [hI'', Set.mem_sdiff, mem_inter_iff, mem_union, mem_Icc] at hu
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hu
      have h₅ : s ≤ u ∧ u ≤ s + ς := by
        by_contra h
        exact h₄ ⟨⟨⟨h₂, h₃⟩, h⟩, h₂, h₃⟩
      rcases h₁ with h₁ | h₁
      · exact Or.inl (le_antisymm h₁.2 h₅.1)
      · exact Or.inr (le_antisymm h₅.2 h₁.1)
  have htr₂ : I'' ∩ Icc r s = Icc r s ∩ Icc r s := by
    rw [inter_self]
    exact inter_eq_right.2 subset_union_left
  have htr₃ : I'' ∩ Icc s t =ᵐ[volume] Icc (s + ς) t ∩ Icc s t := by
    refine starts_ae_eq_of_diff (starts_pair_null s (s + ς)) (fun u hu => ?_) (fun u hu => ?_)
    · simp only [hI'', Set.mem_sdiff, mem_inter_iff, mem_union, mem_Icc] at hu
      obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hu
      rcases h₁ with h₁ | h₁
      · exact Or.inl (le_antisymm h₁.2 h₂)
      · exact absurd ⟨h₁, h₂, h₃⟩ h₄
    · simp only [hI'', Set.mem_sdiff, mem_inter_iff, mem_union, mem_Icc] at hu
      obtain ⟨⟨h₁, h₂⟩, h₄⟩ := hu
      exact absurd ⟨Or.inr h₁, h₂⟩ h₄
  filter_upwards [Foundations.chapmanKolmogorov η d v l hd hv.le hdl Ω P ξ hξ.toIsWhiteNoise
    I'' hI''m r s t hrs (by linarith) x y] with ω hCK
  have hp : 0 < heatKernel (t - r) (y - x) :=
    Foundations.HeightHeat.kernel_pos (sub_pos.2 hrt) _
  have hmass (J : Set ℝ) : transitionKernel η d v ξ J r t x y ω =
      ENNReal.ofReal (heatKernel (t - r) (y - x)) *
        mass η d v ξ J r t (Kernel.const Ω (Measure.dirac (x, y))) ω := by
    simp only [transitionKernel, mass, Kernel.const_apply, lintegral_dirac]
  rw [← ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top,
    ← hmass, ← hmass]
  congr 1
  rw [multi_kernel_congr_ae η (ξ := ξ) hd hv.le hl hI'm hI''m htr₁ x y ω, hCK]
  refine lintegral_congr fun z => ?_
  have hmeas : Measurable fun z' => ENNReal.ofReal (heatKernel ς (z' - z)) *
      transitionKernel η d v ξ (Icc (s + ς) t) (s + ς) t z' y ω := by
    have hK : Measurable fun z' => transitionKernel η d v ξ (Icc (s + ς) t) (s + ς) t z' y ω :=
      ((multi_measurable_transitionKernel η hd hv.le hl hm measurableSet_Icc _ _).comp
        ((measurable_id.prodMk measurable_const).prodMk measurable_const) : _)
    refine (ENNReal.measurable_ofReal.comp ?_).mul hK
    unfold heatKernel
    fun_prop
  rw [multi_kernel_congr η (ξ := ξ) htr₂ x z ω,
    multi_kernel_congr_ae η (ξ := ξ) hd hv.le hl hI''m measurableSet_Icc htr₃ z y ω,
    multi_kernel_split η hd hv.le hl hm (by linarith : s < s + ς) (by linarith : s + ς < t),
    add_sub_cancel_left, ← lintegral_const_mul _ hmeas]
  refine lintegral_congr fun z' => ?_
  rw [mul_assoc]

end KPZ.SHF
