module

public import YMFlow.M3.Proofs.VacuumGraphs.TreeSq
public import YMFlow.Lib.Laplace.RY1

/-!
# The kernels of a gauge condition on the torus as finite matrices

`Comp tg` are the components of the target. They are finitely many (`comp_finite`, from `GaugeTarget.IsRepOn`:
every component is the translate by a coarse vector of a component in the cell). With `kMat` (`𝔨_U`) and `invMat`
(`(𝔨_U𝒟_U(0))⁻¹`) the two identities of `IsGaugeCondOn` say `invMat (k𝒟) = 1`, `(k𝒟) invMat = 1`
(`inv_left`, `inv_right`); `Π_𝔨 = 1 - 𝒟(0) invMat k` (`proj_eq`), `kΠ_𝔨 = 0` (`k_proj`), and `gaugeGramT` is the
Gram determinant of `k𝒟(A)` (`gram_eq`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Laplace (Comp IntLab dMat kMat)

open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} {TT : Type}

/-- The coarse point below `x`. -/
def coarseBelow (b : ℕ) (x : Pt (Torus L)) : Pt (Torus L) := fun α => (((x α).val / b * b : ℕ) : ZMod L)

theorem coarseBelow_val (x : Pt (Torus L)) (α : Dir) :
    (coarseBelow b x α).val = (x α).val / b * b := by
  unfold coarseBelow
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (ZMod.val_lt _)

theorem coarse_coarseBelow (x : Pt (Torus L)) : InCoarseT b (coarseBelow b x) := by
  rw [inCoarseT_iff]
  intro α
  rw [coarseBelow_val, Nat.mul_mod_left]

theorem coarse_neg (h : (L : ℕ) = b * Lc) {v : Pt (Torus L)} (hv : InCoarseT b v) : InCoarseT b (-v) := by
  rw [inCoarseT_iff] at hv ⊢
  intro α
  have := hv α
  show (-(v α)).val % b = 0
  rw [ZMod.neg_val]
  split_ifs with h0
  · simp
  · have hlt := ZMod.val_lt (v α)
    rw [← Nat.dvd_iff_mod_eq_zero] at this ⊢
    exact Nat.dvd_sub ⟨Lc, h⟩ this

theorem cell_sub_coarseBelow (h : (L : ℕ) = b * Lc) (x : Pt (Torus L)) :
    InCellB b (liftPt (x + -coarseBelow b x)) := by
  have hb := YMFlow.Lib.Misc.b_pos h
  intro α
  have e : (x + -coarseBelow b x) α = (((x α).val % b : ℕ) : ZMod L) := by
    rw [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
    unfold coarseBelow
    rw [sub_eq_iff_eq_add, ← Nat.cast_add, Nat.mod_add_div' (x α).val b, ZMod.natCast_zmod_val]
  have hl : (x α).val % b < (L : ℕ) := lt_of_lt_of_le (Nat.mod_lt _ hb) (by rw [h]; exact Nat.le_mul_of_pos_right _ Lc.pos)
  simp only [liftPt, e, ZMod.val_natCast, Nat.mod_eq_of_lt hl]
  exact ⟨by positivity, by exact_mod_cast Nat.mod_lt _ hb⟩

/-- **The components of the target are finitely many.** -/
theorem comp_finite (h : (L : ℕ) = b * Lc) {tg : GaugeTarget (Torus L) N TT}
    (hrep : tg.IsRepOn (InCoarseT b (L := L)) (fun x => InCellB b (liftPt x))) : Finite (Comp tg) := by
  obtain ⟨-, -, -, h0, hadd, -, hsite, hcomp, hfin, -⟩ := hrep
  let Φ : {v : Pt (Torus L) // InCoarseT b v} × {τ : TT // tg.comp τ ∧ InCellB b (liftPt (tg.site τ))} →
      Comp tg := fun p => ⟨tg.shift p.1.1 p.2.1, (hcomp p.1.1 p.1.2 p.2.1).2 p.2.2.1⟩
  refine Finite.of_surjective Φ fun τ => ?_
  set v := coarseBelow b (tg.site τ.1)
  have hv := coarse_coarseBelow (b := b) (tg.site τ.1)
  have hv' := coarse_neg h hv
  refine ⟨(⟨v, hv⟩, ⟨tg.shift (-v) τ.1, (hcomp _ hv' _).2 τ.2, ?_⟩), Subtype.ext ?_⟩
  · rw [hsite _ hv']; exact cell_sub_coarseBelow h _
  · show tg.shift v (tg.shift (-v) τ.1) = τ.1
    rw [← hadd _ _ hv hv', add_neg_cancel, h0]

theorem tsum_comp {tg : GaugeTarget (Torus L) N TT} [Fintype (Comp tg)] (f : TT → ℝ) :
    ∑' τ, (if tg.comp τ then f τ else 0) = ∑ τ : Comp tg, f τ.1 := by
  rw [tsum_eq_sum (s := Finset.univ.map (Function.Embedding.subtype _)) (fun τ hτ => if_neg fun hc =>
    hτ (Finset.mem_map.2 ⟨⟨τ, hc⟩, Finset.mem_univ _, rfl⟩)), Finset.sum_map]
  exact Finset.sum_congr rfl fun τ _ => if_pos τ.2

theorem sum_int (g : GLabT L N → ℝ) :
    ∑ φ : GLabT L N, (if InCoarseT b φ.1 then 0 else g φ) = ∑ φ : IntLab b L N, g φ.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun φ : GLabT L N => ¬ InCoarseT b φ.1) (by simp)
    (fun φ => g φ), Finset.sum_filter]
  exact Finset.sum_congr rfl fun φ _ => by rw [ite_not]

/-- The matrix of `(𝔨_U𝒟_U(0))⁻¹`. -/
def invMat (b : ℕ) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
    (U : Field (Torus L) (SU N)) : Matrix (IntLab b L N) (Comp tg) ℝ := fun φ τ => G.inv U φ.1 τ.1

variable {tg : GaugeTarget (Torus L) N TT} {G : GaugeKernels (Torus L) N TT} {U : Field (Torus L) (SU N)}

theorem inv_left [Fintype (Comp tg)]
    (h1 : ∀ φ φ' : GLabT L N, ¬ InCoarseT b φ.1 → ¬ InCoarseT b φ'.1 →
      ∑' τ : TT, (if tg.comp τ then G.inv U φ τ * ∑' i : FLabT L N, G.k U τ i * gaugeDKer U 0 i φ' else 0) =
        if φ = φ' then 1 else 0) :
    invMat b tg G U * (kMat tg G U * dMat b U 0) = 1 := by
  refine Matrix.ext fun φ φ' => ?_
  have := h1 φ.1 φ'.1 φ.2 φ'.2
  rw [tsum_comp] at this
  simp only [tsum_fintype] at this
  have e : (if φ = φ' then (1 : ℝ) else 0) = if φ.1 = φ'.1 then 1 else 0 := by simp [Subtype.ext_iff]
  rw [one_apply, e, ← this]
  simp only [mul_apply, kMat, invMat, dMat]

theorem inv_right [Fintype (Comp tg)]
    (h2 : ∀ τ τ' : TT, tg.comp τ → tg.comp τ' →
      ∑' φ : GLabT L N, (if InCoarseT b φ.1 then 0 else
        (∑' i : FLabT L N, G.k U τ i * gaugeDKer U 0 i φ) * G.inv U φ τ') = if τ = τ' then 1 else 0) :
    (kMat tg G U * dMat b U 0) * invMat b tg G U = 1 := by
  refine Matrix.ext fun τ τ' => ?_
  have := h2 τ.1 τ'.1 τ.2 τ'.2
  simp only [tsum_fintype] at this
  rw [sum_int] at this
  have e : (if τ = τ' then (1 : ℝ) else 0) = if τ.1 = τ'.1 then 1 else 0 := by simp [Subtype.ext_iff]
  rw [one_apply, e, ← this]
  simp only [mul_apply, kMat, invMat, dMat]

end YMFlow.M3.Proofs.VacuumGraphs
