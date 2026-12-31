module

public import SigmaModel.Proofs.Loc.Reflection.Geometry
public import SigmaModel.Proofs.Loc.Reflection.Observe
public import SigmaModel.Proofs.Obs.Law.BlockKernel

/-! `LocObservationReflection` (L2799), starting from the microscopic bond form (L2779). -/

public section

open MeasureTheory

namespace SigmaModel

namespace LocReflectionProof

private theorem step_cut {n L tf wf t w : ℕ}
    [NeZero L] [NeZero tf] [NeZero wf] [NeZero t] [NeZero w]
    (φ : ℝ → ℝ) (hφ : IsBump φ) (ht : tf = L * t) (hw : wf = L * w)
    (o : Site t w) (d : Fin 2) (he : if d = 0 then Even t else Even w) (b : ℝ) :
    let g := ordinaryGrid φ L
    let K (x : Site t w) (q : Config (Site tf wf) n) (v : Sph n) :=
      g.blockKernel b (fun k => (q ((Periods.square tf wf).siteOf g (Periods.square t w)
        x k) : Amb n)) v
    ∃ a : Site tf wf,
      (∀ x q v, K (locBondReflection o d x) q v = K x (q ∘ locBondReflection a d) v) ∧
      ∀ x ∈ locCutHalf o d, ∀ v, DependsOn (fun q => K x q v) (locCutHalf a d) := by
  subst tf
  subst wf
  exact ⟨liftOrigin L o, fun x q v =>
    blockKernel_reflect (Nat.pos_of_ne_zero (NeZero.ne L)) hφ o x d b q v,
    fun x hx v => blockKernel_depends φ o x d he hx b v⟩

private theorem bare_density_reflect {n : ℕ} (t w : ℕ → ℕ) [∀ k, NeZero (t k)]
    [∀ k, NeZero (w k)] (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (o : Site (t 0) (w 0)) (d : Fin 2) (q : Config (Site (t 0) (w 0)) n) :
    (rectChain t w).locDensity g b β 0 (q ∘ locBondReflection o d) =
      (rectChain t w).locDensity g b β 0 q := by
  change Real.exp (-periodEnergy (Bg.reduceSite (t 0) (w 0)) β (q ∘ locBondReflection o d)) /
    periodPartition (Bg.reduceSite (t 0) (w 0)) n β =
    Real.exp (-periodEnergy (Bg.reduceSite (t 0) (w 0)) β q) /
      periodPartition (Bg.reduceSite (t 0) (w 0)) n β
  rw [periodEnergy_reduceSite, periodEnergy_reduceSite, energy_reflect]

private theorem tower_even (L w i k : ℕ) (h : Even w) : Even (towerSide L w i k) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨L ^ (i - k) * j, by rw [towerSide, hj, mul_add]⟩

private theorem tower_ge (L w i k : ℕ) (hL : 0 < L) : w ≤ towerSide L w i k :=
  Nat.le_mul_of_pos_left _ (pow_pos hL _)

private theorem tower_reflection (n L : ℕ) [NeZero L] (hn : 3 ≤ n)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (hφ : (ordinaryGrid φ L).IsRegular A)
    (β : ℝ) (hβ : 0 < β) (b : ℕ → ℝ) (i : ℕ) (hb : ∀ j < i, 0 < b j)
    (t w : ℕ) [NeZero t] [NeZero w] (ht : 3 ≤ t) (hw : 3 ≤ w) (d : Fin 2)
    (he : if d = 0 then Even t else Even w) :
    let X := rectChain (towerSide L t i) (towerSide L w i)
    let g := fun _ => ordinaryGrid φ L
    ∀ k ≤ i, ∀ o : Site (towerSide L t i k) (towerSide L w i k),
      (∀ q, X.locDensity (n := n) g b β k (q ∘ locBondReflection o d) =
        X.locDensity g b β k q) ∧
      HalfPositive (X.locMarginal (n := n) g b β k) (locCutHalf o d) (locBondReflection o d) := by
  let T := towerSide L t i
  let W := towerSide L w i
  let X := rectChain T W
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hEven (k : ℕ) : if d = 0 then Even (T k) else Even (W k) := by
    by_cases hd : d = 0
    · rw [ite_eq_left hd] at he ⊢
      exact tower_even L t i k he
    · rw [ite_eq_right hd] at he ⊢
      exact tower_even L w i k he
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  intro X' g' k
  induction k with
  | zero =>
      intro _ o
      refine ⟨bare_density_reflect T W g b β o d, ?_⟩
      change HalfPositive (X.locMarginal (n := n) g b β 0) _ _
      rw [rectangular_marginal_zero T W g b β (by omega : 0 < n)]
      exact bare_positive (by omega : 0 < n) hβ.le (ht.trans (tower_ge L t i 0 hL))
        (hw.trans (tower_ge L w i 0 hL)) o d (hEven 0)
  | succ k ih =>
      intro hk o
      have hki : k < i := by omega
      have hg (j : ℕ) (hj : j < k + 1) : (g j).IsRegular A ∧ 0 < b j :=
        ⟨hφ, hb j (hj.trans_le hk)⟩
      obtain ⟨a, hK, hdep⟩ := step_cut (n := n) φ hφ.bump (towerSide_eq_mul L t hki)
        (towerSide_eq_mul L w hki) o d (hEven (k + 1)) (b k)
      obtain ⟨hD, hRP⟩ := ih (by omega) a
      exact ⟨observe_invariant X g b k β (by omega)
          (reflect_involutive a d) (reflect_involutive o d) hK hD,
        observe_positive X g b k β BlockKernel.proof A (by omega) hg
          (locCutHalf a d) (locCutHalf o d) (reflect_involutive o d)
          (reflect_half o d (hEven (k + 1))) hK hdep hRP⟩

end LocReflectionProof

open LocReflectionProof

theorem LocObservationReflection.proof : LocObservationReflection.Stmt := by
  intro n L _ hn _ φ A hφ β hβ b i hb t w _ _ ht hw X o d he μ
  obtain ⟨hD, hRP⟩ := tower_reflection n L hn φ A hφ β hβ b i hb t w ht hw d he i le_rfl o
  refine ⟨?_, hRP⟩
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hg (j : ℕ) (hj : j < i) : (g j).IsRegular A ∧ 0 < b j := ⟨hφ, hb j hj⟩
  have hc :=
    (LocHistoryProof.density_regularity (n := n) X g b β BlockKernel.proof A
      (by omega) hg i le_rfl).1
  exact map_density (product_reflect (by omega : 0 < n) (reflect_involutive o d))
    hc.measurable.ennreal_ofReal (fun q => congrArg ENNReal.ofReal (hD q))

end SigmaModel
