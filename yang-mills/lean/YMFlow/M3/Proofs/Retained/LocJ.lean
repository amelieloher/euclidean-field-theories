module

public import YMFlow.M3.Proofs.Retained.Cls3
public import YMFlow.Lib.Ward.RU1
public import YMFlow.Lib.Ward.RM1
public import YMFlow.M3.Statements.Joint.Retained

/-!
# x.retained, stage B9: the bundle of the joint space

A space of fields on the joint links (`FSp`) gives `Loc`: the fine labels are `fl`, the internal gauge labels are the points outside `bℤ⁴`.
Stationarity gives `𝒦𝒟 = 0` (`KD`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward VX

variable {N : ℕ} {b : ℕ} {X : Lie N}

/-- The internal gauge labels. -/
def inn (b : ℕ) (φ : GLab N) : Prop := ¬ CoP b φ.1

theorem fl_inj' : Function.Injective (fl : FLab N → JLab N) := fun a a' h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Sum.inl_injective h1) h2

variable {h : JLink → ℝ → Lie N → ℝ} {Φ W : List (JLab N) → ℝ → ℝ}

/-- The bundle. -/
abbrev vJo (b : ℕ) (X : Lie N) (h : JLink → ℝ → Lie N → ℝ) (Φ W : List (JLab N) → ℝ → ℝ) : VD (JLab N) (GLab N) :=
  mkVD (wS (jointLinkSites b)) (wS (finePtSites b)) (sJ b) (vJ b X) h Φ W

theorem loc_of_fsp (s : FSp X (jointLinkSites b) (finePtSites b) (sJ b) (vJ b X) h Φ W) {C0 : Type} [Finite C0] {c0 : C0 → JLink}
    (hcel : Cel (jointLinkSites b) c0) : Loc (vJo b X h Φ W) fl (inn b) where
  ok := s.ok hcel
  okb := (s.str hcel).okb
  inj := fl_inj'
  fine φ hφ k hk := by
    have h1 : k.1 ∈ sJ b φ.1 := (Finset.mem_product.1 hk).1
    unfold sJ at h1
    rw [if_neg hφ] at h1
    rcases k with ⟨k | k, α⟩
    · exact ⟨(k, α), rfl⟩
    · exact absurd (Finset.inr_mem_disjSum.1 h1) (Finset.notMem_empty _)
  Bi_ud := (s.str hcel).Bi_ud
  C_ud := (s.str hcel).C3.exta
  C_int φ ω ψ hφ hn := by
    show (if ω.1 = φ.1 then sC φ ω.2 ψ • (1 : T3) else 0) = 0
    by_cases e : ω.1 = φ.1
    · rw [if_pos e]
      rcases hn with hn | hn
      · exact absurd (show inn b ω from fun q => hφ (by rw [← e]; exact q)) hn
      · have q : φ.1 ≠ ψ.1 := fun q => hn fun r => hφ (by rw [q]; exact r)
        rw [show sC φ ω.2 ψ = 0 by unfold sC; exact if_neg q, zero_smul]
    · exact if_neg e
  V_mid i j a c := congrArg tT (funext fun t => s.a.perm ((List.Perm.swap a j [c]).cons i) t)
  W1_zero k := mkVD_W1 s.b k

/-- **`𝒦𝒟 = 0`** on all gauge labels. -/
theorem KD (s : FSp X (jointLinkSites b) (finePtSites b) (sJ b) (vJ b X) h Φ W) {C0 : Type} [Finite C0] {c0 : C0 → JLink}
    (hcel : Cel (jointLinkSites b) c0) (i : JLab N) (φ : GLab N) : mm (vJo b X h Φ W).K (vJo b X h Φ W).D i φ = 0 := by
  have ok := s.ok hcel
  rw [ok.mm_supp _ _ ok.D_supp]
  have c1 : ∀ k, ContDiffAt ℝ 2 (fun t => Φ [i, k] t * vD0 (vJ b X) k φ t) 0 := fun k => (s.a.cd _ _).mul (s.gt.c0 k φ)
  have e0 : ∀ᶠ t in nhds (0 : ℝ), ∑ k ∈ sJ b φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)), Φ [i, k] t * vD0 (vJ b X) k φ t = 0 := by
    have hz := (Filter.eventually_all_finset (sJ b φ.1 ×ˢ (Finset.univ : Finset (LieIdx N)))).2 fun k _ => s.a.st k
    filter_upwards [hz] with t ht
    rw [← s.a.s1 s.g φ i t]
    exact Finset.sum_congr rfl fun k hk => by rw [ht k hk, zero_mul, add_zero]
  have e := tT_congr e0
  rw [tT_zero, tT_sum _ _ c1] at e
  refine (Finset.sum_congr rfl fun k _ => ?_).trans e
  exact (tT_mul (s.a.cd _ _) (s.gt.c0 k φ)).symm

end YMFlow.M3.Proofs.Retained
