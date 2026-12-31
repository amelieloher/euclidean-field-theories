module

public import SigmaModel.Proofs.Exp.SquareSymmetry.GeometryFactors
public import SigmaModel.Proofs.Exp.SquareSymmetry.StateReadouts

/-! Compulsory marked factor of WeightSquareSymmetry (L1437–L1444, L1752). -/

public section

open scoped Matrix Classical
namespace SigmaModel.ExpSquareSymmetry

open ExpTranslation (PlaneStep)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {D : StepData}
  {F : TermFamily 𝕜 n Lattice} {K : WeightFamily 𝕜 n Lattice} {h : Code}
  (J : SquareData D h) (s : StepState n Lattice Lattice)
  (A : Lattice → Option Lattice)
include J

local notation "X" => PlaneStep D F K
local notation "s'" => pushState D.g h s
local notation "G" => J.geometry (F := F) (K := K)
local notation "v" => fineSite D.g h

theorem profile_sym (e : EdgeOf Lattice ⊕ Lattice) :
    (X).profile (s').q (s').V ((X).chosen (pushChoice D.g h A) (s').q)
      (Sum.map (D.g.symBond h) (symMap h) e) =
      (X).profile s.q s.V ((X).chosen A s.q) e := by
  cases e with
  | inl e =>
    simp only [StepOn.profile,Sum.map_inl,Sum.elim_inl]
    rw [stateFineNorm s]
  | inr Y =>
    simp only [StepOn.profile,Sum.map_inr,Sum.elim_inr,stateV,chosen_sym J s A]

theorem choiceWeight_sym (Y : Lattice) :
    (X).choiceWeight (pushChoice D.g h A) (s').q (symMap h Y) = (X).choiceWeight A s.q Y := by
  unfold StepOn.choiceWeight
  rw [mean_sym (F := F) (K := K) J s]
  have he : pushChoice D.g h A (symMap h Y) = (A Y).map v := by
    change (A ((coarseSite h).symm ((coarseSite h) Y))).map v = _
    rw [Equiv.symm_apply_apply]
  rw [he]
  cases A Y with
  | none => rfl
  | some k =>
    change _ * D.g.weight (D.g.symSite h k) = _ * D.g.weight k
    obtain ⟨A,hg⟩ := J.grid
    rw [weight_sym hg h J.compatible]

theorem nearSite_sym (t : ℝ) (x : Lattice) :
    (X).Near (s').m t (Periods.plane.sitePlace (D.g.symSite h x)) ↔
      (X).Near s.m t (Periods.plane.sitePlace x) := by
  rw [sitePlace_sym]
  exact (G).near _ _ _

theorem nearBond_sym (t : ℝ) (e : EdgeOf Lattice) :
    (X).Near (s').m t (Periods.plane.bondPlace (D.g.symBond h e)) ↔
      (X).Near s.m t (Periods.plane.bondPlace e) := by
  change (X).Near (s').m t (edgePlace (D.g.symBond h e)) ↔ _
  rw [fine_edgePlace_sym]
  exact (G).near _ _ _

theorem nearBlock_sym (t : ℝ) (Y : Lattice) :
    (X).Near (s').m t (D.g.blockPlace (symMap h Y)) ↔
      (X).Near s.m t (D.g.blockPlace Y) := by
  rw [blockPlace_sym D.g h J.compatible]
  exact (G).near _ _ _

omit J in
theorem hasOutput_sym : hasOutput (s').m ↔ hasOutput s.m := by
  unfold hasOutput
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨e,rfl⟩ := (coarseBond h).surjective f
    change markEquiv D.g h (.inr (.inr e)) ∈ s.m.map (markEquiv D.g h).toEmbedding at hf
    exact ⟨e,by simpa using hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨symEdge h f,?_⟩
    exact Finset.mem_map.mpr ⟨.inr (.inr f),hf,rfl⟩

theorem markTests_sym (act : Finset (EdgeOf Lattice)) :
    (X).markTests s' (act.map (fineBond D.g h).toEmbedding) (pushChoice D.g h A) =
      (X).markTests s act A := by
  classical
  simp only [StepOn.markTests,Finset.prod_filter]
  rw [show (X).edges (s').B = ((X).edges s.B).map (fineBond D.g h).toEmbedding from
    edges_sym X h J.lawful J.compatible rfl rfl s.B,Finset.prod_map,
    show (s').B = regionMap h s.B from rfl, (G).coarseBonds, regionMap,Finset.prod_map,
    Finset.prod_map]
  have hm1 (e : EdgeOf Lattice) :
      Sum.inl (D.g.symBond h e) ∈ (s').m ↔ Sum.inl e ∈ s.m := by
    change markEquiv D.g h (.inl e) ∈ _ ↔ _
    simp [pushState]
  have hm2 (Y : Lattice) :
      Sum.inr (Sum.inl (symMap h Y)) ∈ (s').m ↔ Sum.inr (Sum.inl Y) ∈ s.m := by
    change markEquiv D.g h (.inr (.inl Y)) ∈ _ ↔ _
    simp [pushState]
  have hm3 (e : EdgeOf Lattice) :
      Sum.inr (Sum.inr (symEdge h e)) ∈ (s').m ↔ Sum.inr (Sum.inr e) ∈ s.m := by
    change markEquiv D.g h (.inr (.inr e)) ∈ _ ↔ _
    simp [pushState]
  apply congrArg₂ (· * ·)
  · apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro e _
      simp only [show (fineBond D.g h).toEmbedding e = D.g.symBond h e from rfl]
      have hp := profile_sym (F := F) (K := K) J s A (.inl e)
      change (X).profile (s').q (s').V ((X).chosen (pushChoice D.g h A) (s').q)
        (.inl (D.g.symBond h e)) = _ at hp
      apply if_congr (nearBond_sym (F := F) (K := K) J s 14 e)
      · apply if_congr (hm1 e)
        · rw [hp]
          apply congrArg (fun t : ℝ => (1 - (X).profile s.q s.V ((X).chosen A s.q) (.inl e)) * t)
          have hm : D.g.symBond h e ∈ act.map (fineBond D.g h).toEmbedding ↔ e ∈ act := by
            change fineBond D.g h e ∈ _ ↔ _
            simp
          have hh : (D.g.symBond h e ∈ act.map (fineBond D.g h).toEmbedding ↔
                D.u < ‖Periods.plane.diff (s').q (D.g.symBond h e)‖) ↔
              (e ∈ act ↔ D.u < ‖Periods.plane.diff s.q e‖) := by
            rw [hm,stateFineNorm s]
          by_cases he : e ∈ act ↔ D.u < ‖Periods.plane.diff s.q e‖
          · rw [ite_eq_left (hh.2 he),ite_eq_left he]
          · rw [ite_eq_right (fun ht => he (hh.1 ht)),ite_eq_right he]
        · exact hp
      · rfl
    · apply Finset.prod_congr rfl
      intro Y _
      simp only [show (coarseSite h).toEmbedding Y = symMap h Y from rfl]
      have hp := profile_sym (F := F) (K := K) J s A (.inr Y)
      change (X).profile (s').q (s').V ((X).chosen (pushChoice D.g h A) (s').q)
        (.inr (symMap h Y)) = _ at hp
      apply if_congr (nearBlock_sym (F := F) (K := K) J s 14 Y)
      · apply congrArg₂ (· * ·)
        · by_cases hy : Sum.inr (Sum.inl Y) ∈ s.m
          · rw [ite_eq_left ((hm2 Y).2 hy),ite_eq_left hy,hp]
          · rw [ite_eq_right (fun ht => hy ((hm2 Y).1 ht)),ite_eq_right hy,hp]
        · exact choiceWeight_sym (F := F) (K := K) J s A Y
      · rfl
  · apply Finset.prod_congr rfl
    intro e _
    simp only [show (coarseBond h).toEmbedding e = symEdge h e from rfl]
    have hh : (Sum.inr (Sum.inr (symEdge h e)) ∈ (s').m ∧
          ‖Periods.plane.diff (s').V (symEdge h e)‖ ≤ D.u') ↔
        (Sum.inr (Sum.inr e) ∈ s.m ∧ ‖Periods.plane.diff s.V e‖ ≤ D.u') := by
      rw [hm3,stateCoarseNorm s]
    by_cases he : Sum.inr (Sum.inr e) ∈ s.m ∧ ‖Periods.plane.diff s.V e‖ ≤ D.u'
    · rw [ite_eq_left (hh.2 he),ite_eq_left he]
    · rw [ite_eq_right (fun ht => he (hh.1 ht)),ite_eq_right he]

end SigmaModel.ExpSquareSymmetry
