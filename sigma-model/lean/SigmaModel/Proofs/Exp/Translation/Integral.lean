module

public import SigmaModel.Proofs.Exp.Translation.Selections
public import SigmaModel.Proofs.Exp.Translation.Sampling
public import SigmaModel.Proofs.Exp.Translation.IntegralReindex

/-!
# WeightTranslation (paper L1092–L1093, L1471, L1481–L1486, L1752)
All the finite index sets, the integrands and both sampling laws transport by
whole-block translation, including the extension guard.
-/

public section

open scoped Matrix Classical
open MeasureTheory

namespace SigmaModel.ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K
variable (h : TranslationData D) (a : Lattice) (C : Finset (StepLabel Lattice Lattice))
  (hc : (PlaneStep D F K).ValidSel C)

include h hc

theorem goodOutput_shift (V : Config Lattice n) :
    (X).GoodOutput (C.image (shiftLabel D.g a)) (fun y => V (y - a)) ↔
      (X).GoodOutput C V := by
  classical
  have hs (l : StepLabel Lattice Lattice) (hl : l ∈ C) :
      Periods.plane.bondsIn ((X).supp (shiftLabel D.g a l)) =
        (Periods.plane.bondsIn ((X).supp l)).image (edgeShift a) := by
    rw [supp_shift (F := F) (K := K) h.grid a hc l hl, bondsIn_shift]
  have hm (f : EdgeOf Lattice) :
      Sum.inr (Sum.inr (edgeShift a f)) ∈ StepOn.patternOf (C.image (shiftLabel D.g a)) ↔
        Sum.inr (Sum.inr f) ∈ StepOn.patternOf C := by
    rw [pattern_shift (D := D)]
    exact mem_image_equiv (markEquiv D.g a) _ (.inr (.inr f))
  unfold StepOn.GoodOutput
  constructor
  · intro hg l hl f hf hnot
    have hm' := hg (shiftLabel D.g a l) (Finset.mem_image_of_mem _ hl)
      (edgeShift a f) (by rw [hs l hl]; exact Finset.mem_image_of_mem _ hf)
      (fun hmem => hnot ((hm f).1 hmem))
    simpa only [diff_shift] using hm'
  · intro hg l hl f hf hnot
    obtain ⟨l₀, hl₀, he⟩ := Finset.mem_image.mp hl
    subst l
    rw [hs l₀ hl₀] at hf
    obtain ⟨f₀,hf₀,he⟩ := Finset.mem_image.mp hf
    subst f
    rw [diff_shift]
    exact hg l₀ hl₀ f₀ hf₀ (fun hmem => hnot ((hm f₀).2 hmem))

omit hc in
private theorem sampledIntegrand_shift (s : StepState n Lattice Lattice)
    (hI : ∀ (q : Config Lattice n) (A : Lattice → Option Lattice),
      (X).integrand (s.B.image (siteShift a)) (C.image (shiftLabel D.g a))
        (fun Y => s.V (Y - a)) (fun Y => A (Y - a)) (fun x => q (x - D.g.mat *ᵥ a)) =
          (X).integrand s.B C s.V A q)
    (σ : (X).drawn s.B s.m → Option D.g.block) (η : Config ((X).fixed s.B s.m) n)
    (Z : (X).free s.B s.m × Fin n → ℝ) :
    let s' := shiftState D.g a s
    (X).integrand s'.B (C.image (shiftLabel D.g a)) s'.V
      ((X).choice s'.B s'.m (choiceEquiv a s σ))
      ((X).sample s'.B s'.m s'.V (fixedConfigEquiv a s η) (noiseConfigEquiv a s Z)) =
        (X).integrand s.B C s.V ((X).choice s.B s.m σ) ((X).sample s.B s.m s.V η Z) := by
  dsimp only
  let s' := shiftState D.g a s
  let A := (X).choice s.B s.m σ
  let q := (X).sample s.B s.m s.V η Z
  have hA : (X).choice s'.B s'.m (choiceEquiv a s σ) = fun y => A (y - a) := by
    funext y
    obtain ⟨Y,rfl⟩ := (Equiv.addRight a).surjective y
    simpa using choice_shift (F := F) (K := K) (D := D) a s σ Y
  have hq : (X).sample s'.B s'.m s'.V (fixedConfigEquiv a s η)
      (noiseConfigEquiv a s Z) = fun x => q (x - D.g.mat *ᵥ a) := by
    funext x
    obtain ⟨y,rfl⟩ := (Equiv.addRight (D.g.mat *ᵥ a)).surjective x
    simpa using sample_shift (F := F) (K := K) h a s η Z y
  rw [hA,hq]
  exact hI q A

theorem weightIn_shift (hn : 0 < n)
    (hI : ∀ (B : Finset Lattice) (V q : Config Lattice n) (A : Lattice → Option Lattice),
      (X).integrand (B.image (siteShift a)) (C.image (shiftLabel D.g a))
        (fun Y => V (Y - a)) (fun Y => A (Y - a)) (fun x => q (x - D.g.mat *ᵥ a)) =
          (X).integrand B C V A q)
    (B : Finset Lattice) (V : Config Lattice n) :
    (X).weightIn (B.image (siteShift a)) (C.image (shiftLabel D.g a)) (fun y => V (y - a)) =
      (X).weightIn B C V := by
  classical
  unfold StepOn.weightIn
  rw [goodOutput_shift (F := F) (K := K) h a C hc V]
  by_cases hg : (X).GoodOutput C V
  · rw [ite_eq_left hg, ite_eq_left hg, pattern_shift (D := D)]
    let s : StepState n Lattice Lattice := ⟨B, StepOn.patternOf C,V,(X).parent V⟩
    let s' := shiftState D.g a s
    let f : ((X).drawn s.B s.m → Option D.g.block) → Config ((X).fixed s.B s.m) n →
        ((X).free s.B s.m × Fin n → ℝ) → 𝕜 :=
      fun σ η Z => (X).integrand B C V ((X).choice s.B s.m σ) ((X).sample s.B s.m V η Z)
    let g : ((X).drawn s'.B s'.m → Option D.g.block) → Config ((X).fixed s'.B s'.m) n →
        ((X).free s'.B s'.m × Fin n → ℝ) → 𝕜 :=
      fun σ η Z => (X).integrand (B.image (siteShift a)) (C.image (shiftLabel D.g a)) s'.V
        ((X).choice s'.B s'.m σ) ((X).sample s'.B s'.m s'.V η Z)
    let e := choiceEquiv (F := F) (K := K) (D := D) a s
    let u := fixedConfigEquiv (F := F) (K := K) (D := D) a s
    let v := noiseConfigEquiv (F := F) (K := K) (D := D) a s
    have heq : ∀ σ η Z, g (e σ) (u η) (v Z) = f σ η Z :=
      sampledIntegrand_shift (F := F) (K := K) h a C s (hI B V)
    have ht := sumIntegral_reindex e u v _ _ _ _
      (fixedConfig_law (F := F) (K := K) a s hn)
      (noiseConfig_law (F := F) (K := K) h a s) f g heq
    calc
      _ = (∑ σ, ∫ η, ∫ Z, g σ η Z ∂((X).noise n s'.B s'.m)
          ∂productUnif ((X).fixed s'.B s'.m) n) := by
        apply Finset.sum_congr
        · exact univ_reindex
        · intro σ _
          rfl
      _ = (∑ σ, ∫ η, ∫ Z, f σ η Z ∂((X).noise n s.B s.m)
          ∂productUnif ((X).fixed s.B s.m) n) := ht
      _ = _ := by
        apply Finset.sum_congr
        · exact univ_reindex
        · intro σ _
          rfl
  · rw [ite_eq_right hg, ite_eq_right hg]

theorem weight_shift (hn : 0 < n)
    (hI : ∀ (B : Finset Lattice) (V q : Config Lattice n) (A : Lattice → Option Lattice),
      (X).integrand (B.image (siteShift a)) (C.image (shiftLabel D.g a))
        (fun Y => V (Y - a)) (fun Y => A (Y - a)) (fun x => q (x - D.g.mat *ᵥ a)) =
          (X).integrand B C V A q)
    (V : Config Lattice n) :
    (X).selections.weight (C.image (shiftLabel D.g a)) V =
      (X).selections.weight C (fun Y => V (Y + a)) := by
  change (X).weightIn (Bg.Polymer.supportUnion (X).supp (C.image (shiftLabel D.g a))) _ V =
    (X).weightIn (Bg.Polymer.supportUnion (X).supp C) C (fun Y => V (Y + a))
  rw [supportUnion_shift (F := F) (K := K) h.grid a C hc]
  have hv : (fun y => V (y - a + a)) = V := by funext y; rw [sub_add_cancel]
  simpa only [hv] using weightIn_shift (F := F) (K := K) h a C hc hn hI _ (fun Y => V (Y + a))

end SigmaModel.ExpTranslation
