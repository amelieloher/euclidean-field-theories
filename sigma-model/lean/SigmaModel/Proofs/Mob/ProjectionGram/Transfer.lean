module

public import SigmaModel.Proofs.Mob.ProjectionGram.History
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Loc.History.Translation

/-! Transfer of the local defect to every translated microscopic cell, L5324. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobProjectionGramAux

noncomputable section

theorem cellScale_radius {t w n L l h : ℕ} [NeZero L] {B : ℕ → ℝ}
    (hnext : costNextLevel B (l+h) = l) (ρ : ℝ → ℝ) (c : ℝ)
    (a : Site t w) (q : Config (Site t w) n) :
    cellScale (L := L) ρ c B (l+h) a q =
      Real.sqrt (B (l+h)/B l) / mobDenom ρ c (B (l+h))
        ‖(Fintype.card (MobOffset (L^h)) : ℝ)⁻¹ • ∑ i : MobOffset (L^h),
          cellDir (L := L) l (childCorner (L := L) l a i) q‖ := by
  unfold cellScale
  simp only [hnext, Nat.add_sub_cancel_left]
  have hs : L^l * L^h = L^(l+h) := (pow_add _ _ _).symm
  unfold mobChildDirections cellDir
  have he (i : MobOffset (L^h)) :
      (fun x : MobOffset (L^l) => mobCellSpins a q (mobChild (sParent := L^(l+h)) i x)) =
        mobCellSpins (s := L^l) (childCorner (L := L) l a i) q := by
    funext x
    exact child_read hs a q i x
  simp_rw [he]
  congr 2
  simp [pow_two, Nat.cast_mul]

theorem cellDefect_radius {t w n L l h : ℕ} [NeZero L] {B : ℕ → ℝ}
    (hnext : costNextLevel B (l+h) = l) (r : ℕ) (ρ : ℝ → ℝ) (c : ℝ)
    (a : Site t w) (q : Config (Site t w) n) :
    cellDefect (L := L) r ρ c B (l+h) a q =
      powerDefect r (cellDir (L := L) (l+h) a q)
        (fun i : MobOffset (L^h) => cellDir (L := L) l (childCorner (L := L) l a i) q)
        (Real.sqrt (B (l+h)/B l) / mobDenom ρ c (B (l+h))
          ‖(Fintype.card (MobOffset (L^h)) : ℝ)⁻¹ • ∑ i : MobOffset (L^h),
            cellDir (L := L) l (childCorner (L := L) l a i) q‖) := by
  unfold cellDefect
  rw [cellScale_radius hnext]
  generalize he : costNextLevel B (l+h) = l' at *
  have hh : l' = l := hnext
  clear he hnext
  subst l'
  generalize he : l+h-l = d' at *
  have hh : d' = h := he.symm.trans (Nat.add_sub_cancel_left l h)
  clear he
  subst d'
  dsimp only
  rw [show l+h-l = h by omega]

theorem cellDefect_translate {t w n L : ℕ} [NeZero L] (r : ℕ) (ρ : ℝ → ℝ)
    (c : ℝ) (B : ℕ → ℝ) (k : ℕ) (a : Site t w) (q : Config (Site t w) n) :
    cellDefect (L := L) r ρ c B k a q =
      cellDefect (L := L) r ρ c B k 0 (fun x => q (a+x)) := by
  have hr (k : ℕ) (x : Site t w) :
      mobCellSpins (s := L^k) x (fun y => q (a+y)) = mobCellSpins (a+x) q := by
    funext y
    simp [mobCellSpins, mobSite, add_assoc]
  unfold cellDefect cellScale cellDir
  simp_rw [hr, add_zero]
  simp [childCorner]

theorem defect_translation_norm {t w n L : ℕ} [NeZero L] [NeZero t] [NeZero w]
    (hn : 3 ≤ n) {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (c : ℝ) (B : ℕ → ℝ)
    (β : ℝ) (p : ℝ≥0∞) (r k : ℕ) (a : Site t w) :
    eLpNorm (cellDefect (L := L) (n := n) r ρ c B k a) p (torusLaw β t w n) =
      eLpNorm (cellDefect (L := L) (n := n) r ρ c B k 0) p (torusLaw β t w n) := by
  let T (q : Config (Site t w) n) := fun x => q (a+x)
  have hT : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  have hm := LocMicroscopicTranslation.proof n hn (Periods.square t w) β a
  change (periodLaw (Bg.reduceSite t w) n β).map (fun q x => q (x+a)) =
    periodLaw (Bg.reduceSite t w) n β at hm
  simp_rw [add_comm _ a, periodLaw_reduceSite] at hm
  have he : cellDefect (L := L) (n := n) r ρ c B k a =
      cellDefect (L := L) (n := n) r ρ c B k 0 ∘ T := by
    funext q
    exact cellDefect_translate _ _ _ _ _ _ _
  rw [he, ← eLpNorm_map_measure
    (measurable_cellDefect hρ r c B k (0 : Site t w)).aestronglyMeasurable hT.aemeasurable]
  exact congrArg (fun μ => eLpNorm (cellDefect (L := L) (n := n) r ρ c B k 0) p μ) hm

end

end SigmaModel.MobProjectionGramAux
