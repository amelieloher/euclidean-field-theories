module

public import SigmaModel.Proofs.Exp.Translation.Marked
public import SigmaModel.Proofs.Exp.Translation.Walks
public import SigmaModel.Proofs.Exp.Translation.Selections

/-! Optional factors and the full selected product in WeightTranslation (L1445–L1486, L1752). -/

public section

open scoped Matrix Classical

namespace SigmaModel.ExpTranslation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice}

local notation "X" => PlaneStep D F K
variable (h : TranslationData D) (a : Lattice) (s : StepState n Lattice Lattice)
local notation "s'" => shiftState D.g a s
local notation "d" => D.g.mat *ᵥ a

include h

theorem expo_shift (hFK : IsSymmetricPair D.sym F K) (κ : TermKind)
    (o : Lattice) (P : Finset Lattice) :
    (X).expo s' κ (o + a) (P.image (siteShift a)) = (X).expo s κ o P := by
  cases κ <;> simp only [StepOn.expo, Finset.image_eq_empty, locExp_shift (F := F) (K := K) h a s,
    matExp_shift (F := F) (K := K) h a s, resExp_shift (F := F) (K := K) h a s,
    tailOut_shift (F := F) (K := K) h a s, tailIn_shift (F := F) (K := K) h a s,
    polyExp_shift (F := F) (K := K) h a s, smoothExp_shift (F := F) (K := K) h a s hFK]
  split_ifs <;> rfl

theorem att_shift (P : Finset Lattice) :
    (X).att s' (P.image (siteShift a)) = (X).att s P := by
  classical
  unfold StepOn.att
  rw [show (X).free (s').B (s').m = ((X).free s.B s.m).image (siteShift d) from
    free_shift a s.B s.m, wide_shift]
  have hp (x : Lattice) :
      Periods.plane.blockOf D.g Periods.plane (x + d) ∈
        (wide D.g Periods.plane D.M 10 P).image (siteShift a) ↔
      Periods.plane.blockOf D.g Periods.plane x ∈ wide D.g Periods.plane D.M 10 P := by
    rw [blockOf_shift h.grid]
    exact mem_image_equiv (Equiv.addRight a) _ _
  simp only [Finset.prod_filter]
  rw [Finset.prod_image (fun _ _ _ _ he => siteShift_injective d he)]
  apply Finset.prod_congr rfl
  intro x _
  by_cases hx : Periods.plane.blockOf D.g Periods.plane x ∈ wide D.g Periods.plane D.M 10 P
  · rw [ite_eq_left ((hp x).2 hx), ite_eq_left hx]
    exact congrArg (X).cutB (turnSq_shift (F := F) (K := K) h a s x)
  · rw [ite_eq_right (fun ht => hx ((hp x).1 ht)), ite_eq_right hx]

theorem chartFactor_shift (o : Lattice) :
    (∏ x ∈ ((X).free (s').B (s').m).filter (fun x =>
      Periods.plane.blockOf D.g Periods.plane x = o + a ∧
        ¬ (X).Near (s').m 14 (Periods.plane.sitePlace x)),
      (X).cutA ((X).turnSq (s').V (s').q x)) =
    ∏ x ∈ ((X).free s.B s.m).filter (fun x =>
      Periods.plane.blockOf D.g Periods.plane x = o ∧
        ¬ (X).Near s.m 14 (Periods.plane.sitePlace x)),
      (X).cutA ((X).turnSq s.V s.q x) := by
  classical
  rw [show (X).free (s').B (s').m = ((X).free s.B s.m).image (siteShift d) from
    free_shift a s.B s.m]
  have hp (x : Lattice) : (Periods.plane.blockOf D.g Periods.plane (x + d) = o + a ∧
      ¬ (X).Near (s').m 14 (Periods.plane.sitePlace (x + d))) ↔
      (Periods.plane.blockOf D.g Periods.plane x = o ∧
      ¬ (X).Near s.m 14 (Periods.plane.sitePlace x)) := by
    rw [blockOf_shift h.grid, add_right_cancel_iff, nearSite_shift a s]
  simp only [Finset.prod_filter]
  rw [Finset.prod_image (fun _ _ _ _ he => siteShift_injective d he)]
  apply Finset.prod_congr rfl
  intro x _
  by_cases hx : Periods.plane.blockOf D.g Periods.plane x = o ∧
      ¬ (X).Near s.m 14 (Periods.plane.sitePlace x)
  · rw [ite_eq_left ((hp x).2 hx), ite_eq_left hx]
    exact congrArg (X).cutA (turnSq_shift (F := F) (K := K) h a s x)
  · rw [ite_eq_right (fun ht => hx ((hp x).1 ht)), ite_eq_right hx]

theorem factor_shift (hFK : IsSymmetricPair D.sym F K) (l : StepLabel Lattice Lattice)
    (hl : ∀ P J, l = .old P J → P.Nonempty) :
    (X).factor s' (shiftLabel D.g a l) = (X).factor s l := by
  have hp := place_shift (F := F) (K := K) h.grid a l hl
  cases l with
  | old P J =>
    simp only [shiftLabel, StepLabel.map, StepOn.factor] at hp ⊢
    rw [hp, att_shift (F := F) (K := K) h a s]
    have hk := (hFK.translate d 0 P J (s').q).2
    have hP : @Finset.image Lattice Lattice (Classical.decEq Lattice) (siteShift d) P =
        P.image (siteShift d) := by
      ext x
      simp only [Finset.mem_image]
    have hJ : @Finset.image (EdgeOf Lattice) (EdgeOf Lattice)
        (@instDecidableEqProd Lattice (Fin 2) (Classical.decEq Lattice) (instDecidableEqFin 2))
        (edgeShift d) J = J.image (edgeShift d) := by
      ext e
      simp only [Finset.mem_image]
    rw [hP, hJ]
    simpa only [shiftState, add_sub_cancel_right] using
      congrArg (fun v => ((X).att s ((X).place (.old P J)) : 𝕜) * v) hk
  | prof e =>
    cases e with
    | inl e =>
      simp only [shiftLabel, StepLabel.map, Sum.map_inl, StepOn.factor] at hp ⊢
      rw [hp, att_shift (F := F) (K := K) h a s]
      have hpr := profile_shift (D := D) (F := F) (K := K) a s (fun _ => none) (.inl e)
      change (X).profile (s').q (s').V ((X).chosen (fun _ => none) (s').q)
        (.inl (edgeShift d e)) = (X).profile s.q s.V ((X).chosen (fun _ => none) s.q)
          (.inl e) at hpr
      rw [hpr]
      simp only [rowPlace, Sum.elim_inl, Periods.bondPlace, Periods.plane, id_eq,
        Prod.eta, edgePlace_shift, beyond_shift a s]
    | inr Y =>
      simp only [shiftLabel, StepLabel.map, Sum.map_inr, StepOn.factor] at hp ⊢
      rw [hp, att_shift (F := F) (K := K) h a s]
      have hpr := profile_shift (D := D) (F := F) (K := K) a s (fun _ => none) (.inr Y)
      change (X).profile (s').q (s').V ((X).chosen (fun _ => none) (s').q)
        (.inr (Y + a)) = (X).profile s.q s.V ((X).chosen (fun _ => none) s.q)
          (.inr Y) at hpr
      rw [hpr]
      simp only [rowPlace, Sum.elim_inr, Periods.plane, id_eq, blockPlace_shift, beyond_shift a s]
  | chart Y =>
    simp only [shiftLabel, StepLabel.map, StepOn.factor, chartFactor_shift (F := F) (K := K) h a s]
  | term κ o P r =>
    simp only [shiftLabel, StepLabel.map, StepOn.factor] at hp ⊢
    rw [hp, att_shift (F := F) (K := K) h a s]
    have hP : @Finset.image Lattice Lattice (Classical.decEq Lattice) (siteShift a) P =
        P.image (siteShift a) := by
      ext x
      simp only [Finset.mem_image]
    rw [hP, expo_shift (F := F) (K := K) h a s hFK κ]
  | _ => rfl

theorem integrand_shift (hFK : IsSymmetricPair D.sym F K)
    (C : Finset (StepLabel Lattice Lattice)) (hc : (X).ValidSel C)
    (B : Finset Lattice) (V q : Config Lattice n) (A : Lattice → Option Lattice) :
    (X).integrand (B.image (siteShift a)) (C.image (shiftLabel D.g a))
      (fun Y => V (Y - a)) (fun Y => A (Y - a)) (fun x => q (x - d)) =
      (X).integrand B C V A q := by
  classical
  let s : StepState n Lattice Lattice := ⟨B, StepOn.patternOf C, V, q⟩
  have hm := pattern_shift (D := D) a C
  have hact : ((X).edges (B.image (siteShift a))).filter
      (fun e => StepLabel.fineMark e true ∈ C.image (shiftLabel D.g a)) =
      (((X).edges B).filter (fun e => StepLabel.fineMark e true ∈ C)).image (edgeShift d) := by
    rw [edges_shift]
    apply image_filter_equiv (edgeEquiv d)
    intro e
    exact shift_mem D.g a C (.fineMark e true)
  unfold StepOn.integrand
  dsimp only
  rw [hm, hact]
  change ((X).marked (shiftState D.g a s) _ (fun Y => A (Y - a)) : 𝕜) *
      ∏ l ∈ C.image (shiftLabel D.g a), (X).factor (shiftState D.g a s) l =
    ((X).marked s _ A : 𝕜) * ∏ l ∈ C, (X).factor s l
  rw [marked_shift (F := F) (K := K) h a s A, Finset.prod_image (fun l _ l' _ he =>
    (show Function.LeftInverse (shiftLabel D.g (-a)) (shiftLabel D.g a) from
      CountRawKept.shiftLabel_inv D.g a).injective he)]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  apply factor_shift (F := F) (K := K) h a s hFK
  rintro P J rfl
  obtain ⟨⟨e, he⟩, hs⟩ := hc.old P J hl
  refine ⟨e.1, hs ?_⟩
  simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
  exact Or.inl ⟨e, he, rfl⟩

end SigmaModel.ExpTranslation

