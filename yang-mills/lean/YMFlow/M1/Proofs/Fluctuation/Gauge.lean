module

public import YMFlow.M1.Proofs.Fluctuation.PartIVb
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Resolvent.Resolvent01

/-!
# Gauge invariance of the energy, density of the finitely supported fields (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow

/-- `T̄` on `ℓ²`. -/
def TopP (p : BlockParams) (hb : 1 ≤ p.b) : Lib.Misc.LL →L[ℝ] Lib.Misc.LL :=
  Lib.Misc.kop p.TbKern (Setup.ST_nonneg p) (Setup.SC_nonneg p) (TbKern_row p) (TbKern_col p hb)

theorem Tb_eq' (p : BlockParams) (hb : 1 ≤ p.b) (A : Field ℤ ℝ) (hA : Memℓ2 A) :
    p.Tb A = ⇑(TopP p hb (Lib.Misc.ofF A hA)) := by
  funext f
  rw [Lib.Resolvent.Tb_eq_tsum]; rfl

theorem Tb_add (p : BlockParams) (A A' : Field ℤ ℝ) : p.Tb (A + A') = p.Tb A + p.Tb A' :=
  funext fun f => (Lib.Resolvent.TbL p f).map_add A A'

theorem grad_fin (φ : Pt ℤ →₀ ℝ) : grad ⇑φ = ⇑(gradFin φ) := by
  funext e; rw [gradFin_apply]

theorem memℓ2_grad (φ : Pt ℤ →₀ ℝ) : Memℓ2 (grad ⇑φ) := by
  rw [grad_fin]; exact Lib.Poly.memℓ2_finsupp _

namespace KData

variable {K : Kern} (G : Lib.Misc.KData K)
include G

/-- `K` on `ℓ²`. -/
def op : Lib.Misc.LL →L[ℝ] Lib.Misc.LL := Lib.Misc.kop K G.hS G.hS G.row G.col

theorem pair_eq (A : Field ℤ ℝ) (hA : Memℓ2 A) :
    K.pair A A = inner ℝ (Lib.Misc.ofF A hA) ((YMFlow.M1.Fluctuation.KData.op G) (Lib.Misc.ofF A hA)) := by
  rw [Kern.pair, Lib.Misc.Setup.act_eq K G.hS G.hS G.row G.col A hA, Lib.Misc.l2inner_eq A _ hA (Lib.Misc.memℓ2_coe _)]
  rfl

theorem op_symm (x y : Lib.Misc.LL) : inner ℝ ((YMFlow.M1.Fluctuation.KData.op G) x) y = inner ℝ x ((YMFlow.M1.Fluctuation.KData.op G) y) :=
  Lib.Misc.kop_symm K G.hS G.hS G.row G.col G.symm x y

theorem op_nonneg (x : Lib.Misc.LL) : 0 ≤ inner ℝ x ((YMFlow.M1.Fluctuation.KData.op G) x) := by
  have h := kop_coercive K G.hS G.hS G.row G.col (c := 0) (fun s a => by
    rw [zero_mul]
    set A : Link ℤ →₀ ℝ := Finsupp.onFinset s (fun i => if i ∈ s then a i else 0) (by
      intro e he; by_contra h; exact he (if_neg h))
    have hA : ∀ i, A i = if i ∈ s then a i else 0 := fun i => Finsupp.onFinset_apply
    have hq := G.psd A
    rw [Lib.Misc.quad_eq_sum_superset K A s Finsupp.support_onFinset_subset] at hq
    refine hq.trans (le_of_eq (Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun e' he' => ?_))
    rw [hA, hA, if_pos he, if_pos he']) x
  simpa [op] using h

theorem pair_nonneg (A : Field ℤ ℝ) (hA : Memℓ2 A) : 0 ≤ K.pair A A := by
  rw [(YMFlow.M1.Fluctuation.KData.pair_eq G) A hA]; exact (YMFlow.M1.Fluctuation.KData.op_nonneg G) _

theorem op_grad (φ : Pt ℤ →₀ ℝ) : (YMFlow.M1.Fluctuation.KData.op G) (Lib.Misc.ofF (grad ⇑φ) (memℓ2_grad φ)) = 0 := by
  ext e
  show Lib.Misc.kact K (grad ⇑φ) e = 0
  unfold Lib.Misc.kact
  rw [grad_fin]
  exact G.vog φ e

theorem pair_add_grad (A : Field ℤ ℝ) (hA : Memℓ2 A) (φ : Pt ℤ →₀ ℝ) :
    K.pair (A + grad ⇑φ) (A + grad ⇑φ) = K.pair A A := by
  rw [(YMFlow.M1.Fluctuation.KData.pair_eq G) _ (Lib.Misc.memℓ2_add hA (memℓ2_grad φ)), (YMFlow.M1.Fluctuation.KData.pair_eq G) A hA]
  have he : Lib.Misc.ofF (A + grad ⇑φ) (Lib.Misc.memℓ2_add hA (memℓ2_grad φ)) =
      Lib.Misc.ofF A hA + Lib.Misc.ofF (grad ⇑φ) (memℓ2_grad φ) := by
    ext e; rfl
  rw [he, map_add, (YMFlow.M1.Fluctuation.KData.op_grad G), add_zero, inner_add_left,
    ← (YMFlow.M1.Fluctuation.KData.op_symm G) (Lib.Misc.ofF (grad ⇑φ) (memℓ2_grad φ)), (YMFlow.M1.Fluctuation.KData.op_grad G), inner_zero_left,
    add_zero]

theorem energy_eq' (p : BlockParams) (hb : 1 ≤ p.b) (B : Field ℤ ℝ) (hB : Memℓ2 B) (x : Lib.Misc.LL) :
    stepEnergy p K B ⇑x = inner ℝ x ((YMFlow.M1.Fluctuation.KData.op G) x) / 2 + ‖Lib.Misc.ofF B hB - TopP p hb x‖ ^ 2 / 2 := by
  unfold stepEnergy
  rw [(YMFlow.M1.Fluctuation.KData.pair_eq G) ⇑x (Lib.Misc.memℓ2_coe x), Setup.ofF_coe, Tb_eq' p hb _ (Lib.Misc.memℓ2_coe x), Setup.ofF_coe]
  rw [show B - ⇑(TopP p hb x) = ⇑(Lib.Misc.ofF B hB - TopP p hb x) from by rw [lp.coeFn_sub]; rfl]
  rw [l2sq_eq _ (Lib.Misc.memℓ2_coe _), Setup.ofF_coe]

theorem energy_nonneg (p : BlockParams) (B A : Field ℤ ℝ) (hA : Memℓ2 A) :
    0 ≤ stepEnergy p K B A := by
  unfold stepEnergy
  have h1 := (YMFlow.M1.Fluctuation.KData.pair_nonneg G) A hA
  have h2 : 0 ≤ l2sq (B - p.Tb A) := tsum_nonneg fun _ => sq_nonneg _
  linarith

/-- Density: a lower bound for the energies of all truncations is a lower bound for the energy. -/
theorem le_energy_of_trunc (p : BlockParams) (hb : 1 ≤ p.b) (B : Field ℤ ℝ) (hB : Memℓ2 B)
    (A : Field ℤ ℝ) (hA : Memℓ2 A) {c : ℝ}
    (h : ∀ s : Finset (Link ℤ), c ≤ stepEnergy p K B ⇑(Lib.Misc.truncF s A)) : c ≤ stepEnergy p K B A := by
  set a := Lib.Misc.ofF A hA
  set F : Lib.Misc.LL → ℝ := fun x => inner ℝ x ((YMFlow.M1.Fluctuation.KData.op G) x) / 2 + ‖Lib.Misc.ofF B hB - TopP p hb x‖ ^ 2 / 2
  have hF : Continuous F := by fun_prop
  have ht : Filter.Tendsto (fun s : Finset (Link ℤ) => ∑ i ∈ s, lp.single 2 i (a i)) Filter.atTop
      (nhds a) := (lp.hasSum_single (by norm_num) a)
  have hlim := (hF.tendsto a).comp ht
  have hEa : stepEnergy p K B A = F a := (YMFlow.M1.Fluctuation.KData.energy_eq' G) p hb B hB a
  rw [hEa]
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  have hz : (∑ i ∈ s, lp.single 2 i (a i) : Lib.Misc.LL) = Lib.Misc.ofF ⇑(Lib.Misc.truncF s A) (Lib.Poly.memℓ2_finsupp _) := by
    ext j; rw [partial_apply, Lib.Misc.ofF_apply, Lib.Misc.ofF_apply, Lib.Misc.truncF_apply]
  rw [hz]
  have := (YMFlow.M1.Fluctuation.KData.energy_eq' G) p hb B hB (Lib.Misc.ofF ⇑(Lib.Misc.truncF s A) (Lib.Poly.memℓ2_finsupp _))
  simp only [F]
  rw [← this]
  exact h s

theorem stepInf_le_free (p : BlockParams) (B A : Field ℤ ℝ) (hA : FreeL2 p.b A) :
    stepInf p K B ≤ stepEnergy p K B A :=
  ciInf_le (Setup.bddBelow_of fun A' : {A : Field ℤ ℝ // FreeL2 p.b A} =>
    (YMFlow.M1.Fluctuation.KData.energy_nonneg G) p B A'.1 A'.2.1) ⟨A, hA⟩

/-- `stepInf` is the infimum over the finitely supported fields vanishing on the tree. -/
theorem le_stepInf (p : BlockParams) (hb : 1 ≤ p.b) (B : Field ℤ ℝ) (hB : Memℓ2 B) {c : ℝ}
    (h : ∀ A : Link ℤ →₀ ℝ, (∀ e, inTree p.b e → A e = 0) → c ≤ stepEnergy p K B ⇑A) :
    c ≤ stepInf p K B :=
  le_ciInf fun A => (YMFlow.M1.Fluctuation.KData.le_energy_of_trunc G) p hb B hB A.1 A.2.1 fun s =>
    h (Lib.Misc.truncF s A.1) fun e he => by rw [Lib.Misc.truncF_apply, A.2.2 e he]; simp

/-- Adding a gradient of a finitely supported function changes the energy only through `T̄`. -/
theorem energy_add_grad (p : BlockParams) (B A : Field ℤ ℝ) (hA : Memℓ2 A) (φ : Pt ℤ →₀ ℝ) :
    stepEnergy p K B (A + grad ⇑φ) = K.pair A A / 2 + l2sq (B - p.Tb A - p.Tb (grad ⇑φ)) / 2 := by
  unfold stepEnergy
  rw [(YMFlow.M1.Fluctuation.KData.pair_add_grad G) A hA φ, Tb_add, sub_sub]

end KData

end YMFlow.M1.Fluctuation
