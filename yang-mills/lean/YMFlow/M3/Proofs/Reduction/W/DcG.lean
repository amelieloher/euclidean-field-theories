module

public import YMFlow.M3.Proofs.Reduction.W.CvG

/-!
(Copied from `YMFlow.M3.Proofs.Ward.DcG` (proof of l.ward), namespace `YMFlow.M3.Proofs.Reduction`.)
# l.ward, helper: the structural bounds of the bundle `mkVD`

The bounds `Str` follow from the decay of the derivatives of the two actions for each fixed first label, from the covariance, and
from the locality of the gauge transformations.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {Ix C0 : Type}

variable [DecidableEq Ix] {X : Lie N} {dF : SiteData Ix} {dG : SiteData (Pt ℤ)} {supp : Pt ℤ → Finset Ix}
  {v : Ix → GLab N → ℝ → Lie N → Lie N} {h : Ix → ℝ → Lie N → ℝ} {Φ W : List (Ix × LieIdx N) → ℝ → ℝ}

/-- **The structural bounds of `mkVD`.** -/
theorem mkVD_str [Finite C0] {c0 : C0 → Ix} (sF : Lib.Ward.SOk dF) (sG : Lib.Ward.SOk dG) (hcel : Lib.Ward.Cel dF c0) (g : Lib.Ward.GaugeV_Reduction supp v h)
    (hfin : ∀ k : Ix, {x | k ∈ supp x}.Finite) (cv : Lib.Ward.CvOk X dF dG (Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W))
    (b : ActCd W) (da : Lib.Ward.ActDc dF Φ) (db : Lib.Ward.ActDc dF W) (gt : Lib.Ward.GaugeT v h) :
    Lib.Ward.Str (Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W) (fun p => dF.pos p.1) (fun p => dG.pos p.1) where
  wF _ := rfl
  wG _ := rfl
  K := cv.K.dec sF hcel sF fun i K => by
    obtain ⟨E, hE⟩ := da i 1 K
    exact ⟨E, fun j => by
      have := hE [j] rfl
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      exact this⟩
  S := cv.S.dec sF hcel sF sF fun i K => by
    obtain ⟨E, hE⟩ := da i 2 K
    exact ⟨E, fun j k => by
      have := hE [j, k] rfl
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      exact this⟩
  V4 := cv.V4.dec sF hcel sF sF sF fun i K => by
    obtain ⟨E, hE⟩ := da i 3 K
    exact ⟨E, fun j k l => by
      have := hE [j, k, l] rfl
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
      rw [mul_assoc (Lib.Ward.dd _ _)]
      exact this⟩
  D := cv.D.dec sF hcel sG fun i K => by
    refine Lib.Taylor.bdd_of_fin _ (s := {φ : GLab N | i.1 ∈ supp φ.1}) ?_ fun φ hφ => ?_
    · exact ((hfin i.1).prod (Set.finite_univ (α := LieIdx N))).subset fun φ hφ => ⟨hφ, trivial⟩
    · have : (Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W).D i φ = 0 := (congrArg Lib.Ward.tT (funext fun t => g.off0 hφ t)).trans Lib.Ward.tT_zero
      rw [this, Lib.Ward.n3_zero, zero_mul]
  D1 := cv.D1.dec sF hcel sF sG fun i K => by
    obtain ⟨E, hE⟩ := Lib.Taylor.bdd_of_fin (fun p : (Ix × LieIdx N) × GLab N => Lib.Ward.n3 ((Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W).D1 i p.1 p.2) *
      (Lib.Ward.dd (dF.pos i.1) (dF.pos p.1.1) * Lib.Ward.dd (dF.pos i.1) (dG.pos p.2.1)) ^ K)
      (s := ({i.1} ×ˢ Set.univ) ×ˢ ({x | i.1 ∈ supp x} ×ˢ Set.univ))
      (((Set.finite_singleton _).prod Set.finite_univ).prod ((hfin i.1).prod Set.finite_univ)) fun p hp => by
        have : (Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W).D1 i p.1 p.2 = 0 := by
          refine (congrArg Lib.Ward.tT (funext fun t => ?_)).trans Lib.Ward.tT_zero
          by_cases e : i.1 = p.1.1
          · exact (GaugeV.off1 g) i (fun q => hp ⟨⟨e.symm, trivial⟩, ⟨e ▸ q, trivial⟩⟩) t
          · exact if_neg e
        simp only [this, Lib.Ward.n3_zero, zero_mul]
    exact ⟨E, fun j k => hE (j, k)⟩
  D2 := cv.D2.dec sF hcel sF sF sG fun i K => by
    obtain ⟨E, hE⟩ := Lib.Taylor.bdd_of_fin (fun p : (Ix × LieIdx N) × (Ix × LieIdx N) × GLab N =>
      Lib.Ward.n3 ((Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W).D2 i p.1 p.2.1 p.2.2) *
      (Lib.Ward.dd (dF.pos i.1) (dF.pos p.1.1) * Lib.Ward.dd (dF.pos i.1) (dF.pos p.2.1.1) * Lib.Ward.dd (dF.pos i.1) (dG.pos p.2.2.1)) ^ K)
      (s := ({i.1} ×ˢ Set.univ) ×ˢ ({i.1} ×ˢ Set.univ) ×ˢ ({x | i.1 ∈ supp x} ×ˢ Set.univ))
      (((Set.finite_singleton _).prod Set.finite_univ).prod (((Set.finite_singleton _).prod Set.finite_univ).prod
        ((hfin i.1).prod Set.finite_univ))) fun p hp => by
        have : (Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W).D2 i p.1 p.2.1 p.2.2 = 0 := by
          refine (congrArg Lib.Ward.tT (funext fun t => ?_)).trans Lib.Ward.tT_zero
          by_cases e : i.1 = p.2.1.1 ∧ p.1.1 = p.2.1.1
          · exact (GaugeV.off2 g) i p.1 (fun q => hp ⟨⟨e.2.trans e.1.symm, trivial⟩, ⟨e.1.symm, trivial⟩, ⟨e.1 ▸ q, trivial⟩⟩) t
          · exact if_neg e
        simp only [this, Lib.Ward.n3_zero, zero_mul]
    exact ⟨E, fun j k l => hE (j, k, l)⟩
  W2 := cv.W2.dec sF hcel sF fun i K => by
    obtain ⟨E, hE⟩ := db i 1 K
    obtain ⟨E', hE'⟩ := Lib.Taylor.bdd_of_fin (fun j : Ix × LieIdx N => Lib.Ward.n3 (Lib.Ward.tT (Lib.Ward.vH2 h i j)) * Lib.Ward.dd (dF.pos i.1) (dF.pos j.1) ^ K)
      (s := {i.1} ×ˢ Set.univ) ((Set.finite_singleton _).prod Set.finite_univ) fun j hj => by
        have : Lib.Ward.tT (Lib.Ward.vH2 h i j) = 0 :=
          (congrArg Lib.Ward.tT (funext fun t => if_neg fun e => hj ⟨e.symm, trivial⟩)).trans Lib.Ward.tT_zero
        rw [this, Lib.Ward.n3_zero, zero_mul]
    refine ⟨E + E', fun j => ?_⟩
    have e : (Lib.Ward.mkVD (Lib.Ward.wS dF) (Lib.Ward.wS dG) supp v h Φ W).W2 i j = Lib.Ward.tT (W [i, j]) + Lib.Ward.tT (Lib.Ward.vH2 h i j) := Lib.Ward.tT_add (b.cd _ _) (gt.ch _ _)
    have h1 := hE [j] rfl
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    rw [e]
    refine (mul_le_mul_of_nonneg_right (Lib.Ward.n3_add_le _ _) (pow_nonneg (by linarith [Lib.Ward.one_le_dd (dF.pos i.1) (dF.pos j.1)]) _)).trans ?_
    rw [add_mul]
    exact add_le_add h1 (hE' j)
  CC := by
    obtain ⟨E, h0, hE⟩ := Lib.Ward.sC_bdd (N := N)
    refine ⟨0, fun K => ⟨3 * E, by positivity, fun a => ?_⟩⟩
    obtain ⟨φ, ω, ψ⟩ := a
    rw [pow_zero, mul_one]
    show Lib.Ward.n3 (if ω.1 = φ.1 then Lib.Ward.sC φ ω.2 ψ • (1 : Lib.Ward.T3) else 0) * (Lib.Ward.dd (dG.pos φ.1) (dG.pos ω.1) * Lib.Ward.dd (dG.pos φ.1) (dG.pos ψ.1)) ^ K ≤ _
    split_ifs with e1
    · by_cases e2 : φ.1 = ψ.1
      · rw [e1, ← e2, Lib.Ward.dd_self, one_mul, one_pow, mul_one]
        exact (Lib.Ward.n3_smul_one _).trans (by linarith [hE φ ω.2 ψ])
      · rw [Lib.Ward.sC, if_neg e2, zero_smul, Lib.Ward.n3_zero, zero_mul]; positivity
    · rw [Lib.Ward.n3_zero, zero_mul]; positivity

end YMFlow.M3.Proofs.Reduction
