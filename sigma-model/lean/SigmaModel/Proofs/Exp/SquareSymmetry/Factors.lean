module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Marked
public import SigmaModel.Proofs.Exp.SquareSymmetry.NonlocalTerms
public import SigmaModel.Proofs.Exp.SquareSymmetry.Walks
public import SigmaModel.Proofs.Exp.SquareSymmetry.Tail
public import SigmaModel.Proofs.Exp.SquareSymmetry.FactorBase

/-! Optional factors and selected products (L1445–L1486, L1752). -/

public section

open scoped Matrix Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (J : SquareData D h) (s : StepState n Lattice Lattice)
include J

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "G" => J.geometry (F := F) (K := K)
local notation "v" => fineSite D.g h
local notation "b" => fineBond D.g h

theorem expo_sym (hFK : IsSymmetricPair D.sym F K) (κ : TermKind)
    (o : Lattice) (P : Finset Lattice) :
    (X).expo s' κ (symMap h o) (regionMap h P) = (X).expo s κ o P := by
  cases κ
  · simp only [StepOn.expo,regionMap,Finset.map_eq_empty,locExp_sym (F := F) (K := K) J s]
    split_ifs <;> rfl
  all_goals simp only [StepOn.expo,matExp_sym (F := F) (K := K) J s,
    resExp_sym (F := F) (K := K) J s,
    tailOut_sym (F := F) (K := K) J s,tailIn_sym (F := F) (K := K) J s,
    polyExp_sym (F := F) (K := K) J s,smoothExp_sym (F := F) (K := K) J s hFK]

theorem factor_sym (hFK : IsSymmetricPair D.sym F K) (l : StepLabel Lattice Lattice) :
    (X).factor s' (symLabel D.g h l) = (X).factor s l := by
  have hp : (X).place (symLabel D.g h l) = regionMap h ((X).place l) := by
    rw [place_sym X h rfl rfl J.lawful J.compatible]
    ext y
    simp only [regionMap,Finset.mem_map,Finset.mem_image,Equiv.toEmbedding_apply]
    rfl
  cases l with
  | old P E =>
    have hk := (input_sym J s hFK 0 P E).2
    simp only [symLabel,StepLabel.map,StepOn.factor] at hp ⊢
    rw [hp,att_sym J s]
    have hP : @Finset.image Lattice Lattice (Classical.decEq Lattice) (D.g.symSite h) P =
        P.map (v).toEmbedding := by
      ext x
      simp only [Finset.mem_image,Finset.mem_map,Equiv.toEmbedding_apply,fineSite_apply]
    have hE : @Finset.image (EdgeOf Lattice) (EdgeOf Lattice)
        (@instDecidableEqProd Lattice (Fin 2) (Classical.decEq Lattice) (instDecidableEqFin 2))
        (D.g.symBond h) E = E.map (b).toEmbedding := by
      ext e
      simp only [Finset.mem_image,Finset.mem_map,Equiv.toEmbedding_apply,fineBond_apply]
    rw [hP,hE]
    exact congrArg (fun z => ((X).att s ((X).place (.old P E)) : 𝕜) * z) hk
  | prof e =>
    cases e with
    | inl e =>
      simp only [symLabel,StepLabel.map,Sum.map_inl,StepOn.factor] at hp ⊢
      rw [hp,att_sym J s]
      have he := profile_sym (F := F) (K := K) J s (fun _ => none) (.inl e)
      change (X).profile (s').q (s').V ((X).chosen (fun _ => none) (s').q)
        (.inl (D.g.symBond h e)) = _ at he
      rw [he]
      simp only [rowPlace,Sum.elim_inl,Periods.bondPlace,Periods.plane,id_eq,
        Prod.eta,fine_edgePlace_sym,beyond_sym J s]
    | inr Y =>
      simp only [symLabel,StepLabel.map,Sum.map_inr,StepOn.factor] at hp ⊢
      rw [hp,att_sym J s]
      have he := profile_sym (F := F) (K := K) J s (fun _ => none) (.inr Y)
      change (X).profile (s').q (s').V ((X).chosen (fun _ => none) (s').q)
        (.inr (symMap h Y)) = _ at he
      rw [he]
      simp only [rowPlace,Sum.elim_inr,Periods.plane,id_eq,blockPlace_sym D.g h J.compatible,
        beyond_sym J s]
  | chart Y =>
    simp only [symLabel,StepLabel.map,StepOn.factor,chartFactor_sym (F := F) (K := K) J s]
  | term κ o P r =>
    simp only [symLabel,StepLabel.map,StepOn.factor] at hp ⊢
    rw [hp,att_sym J s]
    have hP : @Finset.image Lattice Lattice (Classical.decEq Lattice) (symMap h) P =
        regionMap h P := by
      ext x
      simp only [regionMap,Finset.mem_image,Finset.mem_map,Equiv.toEmbedding_apply]
      rfl
    rw [hP,expo_sym J s hFK κ]
  | _ => rfl

theorem integrand_sym (hFK : IsSymmetricPair D.sym F K)
    (C : Finset (StepLabel Lattice Lattice))
    (B : Finset Lattice) (V q : Config Lattice n) (A : Lattice → Option Lattice) :
    (X).integrand (regionMap h B) (C.image (symLabel D.g h))
      (V ∘ (coarseSite h).symm) (pushChoice D.g h A) (q ∘ (v).symm) =
      (X).integrand B C V A q := by
  classical
  let s : StepState n Lattice Lattice := ⟨B,StepOn.patternOf C,V,q⟩
  have hm := pattern_sym D.g h C
  have hi := (labelEquiv D.g h).1
  have hact : ((X).edges (regionMap h B)).filter
      (fun e => StepLabel.fineMark e true ∈ C.image (symLabel D.g h)) =
      (((X).edges B).filter (fun e => StepLabel.fineMark e true ∈ C)).map (b).toEmbedding := by
    rw [edges_sym X h J.lawful J.compatible rfl rfl]
    ext e
    obtain ⟨e,rfl⟩ := (b).surjective e
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,Finset.mem_filter]
    change (_ ∧ symLabel D.g h (.fineMark e true) ∈ _) ↔ _
    simp only [Finset.mem_image,hi.eq_iff,exists_eq_right]
  unfold StepOn.integrand
  dsimp only
  rw [hm,hact]
  change ((X).marked (pushState D.g h s) _ (pushChoice D.g h A) : 𝕜) *
      ∏ l ∈ C.image (symLabel D.g h), (X).factor (pushState D.g h s) l =
    ((X).marked s _ A : 𝕜) * ∏ l ∈ C, (X).factor s l
  rw [marked_sym J s A,Finset.prod_image (fun l _ l' _ he => hi he)]
  congr 1
  apply Finset.prod_congr rfl
  intro l _
  exact factor_sym J s hFK l

end SigmaModel.ExpSquareSymmetry
