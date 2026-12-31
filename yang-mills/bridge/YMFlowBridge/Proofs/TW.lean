import YMFlowBridge.Statements.Admissible
import YMFlow.Proofs.Convergence
import Mathlib.Tactic.Group
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases

/-!
# Proof of TW: Wilson's energy is admissible

The proof uses the Core only (no OpenAI code, no other statement). Section 1 (invariance of Wilson's action) is copied from `lean/tests/Tests.lean` §4 (same authors).
-/

noncomputable section

namespace Bridge.TW

open YMFlow

section Invariance

variable {R : Type} [CommRing R] {N : ℕ}

theorem Sym.apply_add_unit (Θ : Sym R) (x : Pt R) (i : Dir) :
    Θ.apply (x + unit i) = Θ.apply x + Θ.sgn (Θ.perm i) • unit (Θ.perm i) := by
  funext k
  simp only [Sym.apply, Pi.add_apply, unit, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = Θ.perm i
  · subst hk
    simp
    ring
  · have : Θ.perm.symm k ≠ i := fun h => hk (by rw [← h]; simp)
    simp [hk, this]

theorem rho_mul_comm (a b : SU N) : rho (a * b) = rho (b * a) := by
  unfold rho
  rw [show ((a * b : SU N) : Matrix (Fin N) (Fin N) ℂ) = (a : Matrix (Fin N) (Fin N) ℂ) * b from rfl,
    show ((b * a : SU N) : Matrix (Fin N) (Fin N) ℂ) = (b : Matrix (Fin N) (Fin N) ℂ) * a from rfl,
    Matrix.trace_mul_comm]

theorem rho_conj (g a : SU N) : rho (g * a * g⁻¹) = rho a := by
  rw [rho_mul_comm, inv_mul_cancel_left]

theorem rho_inv (a : SU N) : rho a⁻¹ = rho a := by
  unfold rho
  rw [show ((a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = star (a : Matrix (Fin N) (Fin N) ℂ) from rfl,
    Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

theorem hol_gaugeAct (g : Gauge R N) (U : Field R (SU N)) (p : Plaq R) :
    hol (gaugeAct g U) p = g p.1 * hol U p * (g p.1)⁻¹ := by
  obtain ⟨x, ⟨⟨i, j⟩, _⟩⟩ := p
  simp only [hol, gaugeAct, Link.tgt]
  rw [add_right_comm x (unit j) (unit i)]
  group

/-- Wilson's action is gauge invariant. -/
theorem gaugeInv_wilsonAction (N : ℕ) (L : ℕ+) :
    GaugeInv (wilsonAction (N := N) (L := L)) := by
  intro g U
  unfold wilsonAction
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hol_gaugeAct, rho_conj]

/-- The holonomy around the square at `x` spanned by `e_i`, then `e_j`, for any two directions. -/
def holAt (V : Field R (SU N)) (x : Pt R) (i j : Dir) : SU N :=
  V (x, i) * V (x + unit i, j) * (V (x + unit j, i))⁻¹ * (V (x, j))⁻¹

theorem holAt_swap (V : Field R (SU N)) (x : Pt R) (i j : Dir) :
    holAt V x j i = (holAt V x i j)⁻¹ := by
  simp only [holAt]
  group

theorem pull_of_false {G : Type} [Group G] (Θ : Sym R) (U : Link R → G) (i : Dir)
    (h : Θ.flip (Θ.perm i) = false) (x : Pt R) : Θ.pull U (x, i) = U (Θ.apply x, Θ.perm i) := by
  simp [Sym.pull, Sym.applyLink, h]

theorem pull_of_true {G : Type} [Group G] (Θ : Sym R) (U : Link R → G) (i : Dir)
    (h : Θ.flip (Θ.perm i) = true) (x : Pt R) :
    Θ.pull U (x, i) = (U (Θ.apply x - unit (Θ.perm i), Θ.perm i))⁻¹ := by
  simp [Sym.pull, Sym.applyLink, h]

theorem apply_add_of_false (Θ : Sym R) (i : Dir) (h : Θ.flip (Θ.perm i) = false) (x : Pt R) :
    Θ.apply (x + unit i) = Θ.apply x + unit (Θ.perm i) := by
  rw [Sym.apply_add_unit Θ x i]
  simp [Sym.sgn, h]

theorem apply_add_of_true (Θ : Sym R) (i : Dir) (h : Θ.flip (Θ.perm i) = true) (x : Pt R) :
    Θ.apply (x + unit i) = Θ.apply x - unit (Θ.perm i) := by
  rw [Sym.apply_add_unit Θ x i]
  simp [Sym.sgn, h, sub_eq_add_neg]

/-- The lowest corner of the image under `Θ` of the square at `x` spanned by `e_i`, `e_j`. -/
def corner (Θ : Sym R) (x : Pt R) (i j : Dir) : Pt R :=
  Θ.apply x - (if Θ.flip (Θ.perm i) then unit (Θ.perm i) else 0) -
    (if Θ.flip (Θ.perm j) then unit (Θ.perm j) else 0)

theorem rho_eq_of_conj {u v : SU N} (g : SU N) (h : u = g * v * g⁻¹) : rho u = rho v := by
  rw [h, rho_conj]

theorem rho_eq_of_conj_inv {u v : SU N} (g : SU N) (h : u = g * v⁻¹ * g⁻¹) : rho u = rho v := by
  rw [h, rho_conj, rho_inv]

/-- The holonomy of the pulled-back field around a square is conjugate to the holonomy of the field
around the image square, or to its inverse. -/
theorem rho_holAt_pull (Θ : Sym R) (U : Field R (SU N)) (x : Pt R) (i j : Dir) :
    rho (holAt (Θ.pull U) x i j) = rho (holAt U (corner Θ x i j) (Θ.perm i) (Θ.perm j)) := by
  unfold corner
  cases ha : Θ.flip (Θ.perm i) <;> cases hb : Θ.flip (Θ.perm j)
  · simp only [holAt, pull_of_false Θ U i ha, pull_of_false Θ U j hb, apply_add_of_false Θ i ha,
      apply_add_of_false Θ j hb, Bool.false_eq_true, ↓reduceIte, sub_zero]
  · simp only [holAt, pull_of_false Θ U i ha, pull_of_true Θ U j hb, apply_add_of_false Θ i ha,
      apply_add_of_true Θ j hb, Bool.false_eq_true, ↓reduceIte, sub_zero, inv_inv,
      sub_add_eq_add_sub]
    exact rho_eq_of_conj_inv (U (Θ.apply x - unit (Θ.perm j), Θ.perm j))⁻¹ (by group)
  · simp only [holAt, pull_of_true Θ U i ha, pull_of_false Θ U j hb, apply_add_of_true Θ i ha,
      apply_add_of_false Θ j hb, Bool.false_eq_true, ↓reduceIte, sub_zero, inv_inv,
      sub_add_eq_add_sub]
    exact rho_eq_of_conj_inv (U (Θ.apply x - unit (Θ.perm i), Θ.perm i))⁻¹ (by group)
  · simp only [holAt, pull_of_true Θ U i ha, pull_of_true Θ U j hb, apply_add_of_true Θ i ha,
      apply_add_of_true Θ j hb, ↓reduceIte, inv_inv, sub_add_eq_add_sub]
    rw [sub_right_comm (Θ.apply x) (unit (Θ.perm j)) (unit (Θ.perm i))]
    exact rho_eq_of_conj
      ((U (Θ.apply x - unit (Θ.perm i), Θ.perm i))⁻¹ *
        (U (Θ.apply x - unit (Θ.perm i) - unit (Θ.perm j), Θ.perm j))⁻¹) (by group)

theorem Sym.apply_injective (Θ : Sym R) : Function.Injective Θ.apply := by
  intro x x' h
  funext k
  have h1 := congrFun h (Θ.perm k)
  simp only [Sym.apply, Equiv.symm_apply_apply, add_left_inj] at h1
  have hs : Θ.sgn (Θ.perm k) * Θ.sgn (Θ.perm k) = 1 := by
    unfold Sym.sgn
    split <;> simp
  calc x k = Θ.sgn (Θ.perm k) * (Θ.sgn (Θ.perm k) * x k) := by rw [← mul_assoc, hs, one_mul]
    _ = Θ.sgn (Θ.perm k) * (Θ.sgn (Θ.perm k) * x' k) := by rw [h1]
    _ = x' k := by rw [← mul_assoc, hs, one_mul]

theorem corner_injective (Θ : Sym R) (i j : Dir) : Function.Injective fun x => corner Θ x i j := by
  intro x x' h
  simp only [corner, sub_left_inj] at h
  exact Sym.apply_injective Θ h

/-- For a symmetric `f`, twice the sum over `i < j` is the sum over `i ≠ j`. -/
theorem two_mul_sum_lt (f : Dir → Dir → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ ij : Dir × Dir, (if ij.1 < ij.2 then f ij.1 ij.2 else 0) =
      ∑ ij : Dir × Dir, (if ij.1 ≠ ij.2 then f ij.1 ij.2 else 0) := by
  have hswap : ∑ ij : Dir × Dir, (if ij.1 < ij.2 then f ij.1 ij.2 else 0) =
      ∑ ij : Dir × Dir, (if ij.2 < ij.1 then f ij.1 ij.2 else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm Dir Dir) _ _ fun ij => ?_
    rcases ij with ⟨i, j⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [hf]
  rw [two_mul]
  nth_rewrite 2 [hswap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rcases lt_trichotomy ij.1 ij.2 with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

/-- Permuting both directions does not change a sum over `i ≠ j`. -/
theorem sum_ne_perm (σ : Equiv.Perm Dir) (f : Dir → Dir → ℝ) :
    ∑ ij : Dir × Dir, (if ij.1 ≠ ij.2 then f (σ ij.1) (σ ij.2) else 0) =
      ∑ ij : Dir × Dir, (if ij.1 ≠ ij.2 then f ij.1 ij.2 else 0) :=
  Fintype.sum_equiv (σ.prodCongr σ) _ _ fun ij => by simp [σ.injective.ne_iff]

theorem wilsonAction_eq {L : ℕ+} (V : Field (Torus L) (SU N)) :
    wilsonAction V = ∑ x : Pt (Torus L), ∑ ij : Dir × Dir,
      (if ij.1 < ij.2 then rho (holAt V x ij.1 ij.2) else 0) := by
  unfold wilsonAction
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter,
    Finset.sum_subtype (p := fun ij : Dir × Dir => ij.1 < ij.2)
      (Finset.univ.filter fun ij : Dir × Dir => ij.1 < ij.2) (by simp)]
  rfl

/-- Wilson's action is invariant under the symmetries of the torus. -/
theorem symInv_wilsonAction (N : ℕ) (L : ℕ+) : SymInv (wilsonAction (N := N) (L := L)) := by
  intro Θ U
  have hsymm : ∀ (V : Field (Torus L) (SU N)) x i j, rho (holAt V x i j) = rho (holAt V x j i) := by
    intro V x i j
    rw [holAt_swap, rho_inv]
  have key : ∀ V : Field (Torus L) (SU N), 2 * wilsonAction V =
      ∑ x : Pt (Torus L), ∑ ij : Dir × Dir,
        (if ij.1 ≠ ij.2 then rho (holAt V x ij.1 ij.2) else 0) := by
    intro V
    rw [wilsonAction_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact two_mul_sum_lt (fun i j => rho (holAt V x i j)) (hsymm V x)
  have h2 : 2 * wilsonAction (Θ.pull U) = 2 * wilsonAction U := by
    rw [key, key]
    calc ∑ x : Pt (Torus L), ∑ ij : Dir × Dir,
          (if ij.1 ≠ ij.2 then rho (holAt (Θ.pull U) x ij.1 ij.2) else 0)
        = ∑ x : Pt (Torus L), ∑ ij : Dir × Dir, (if ij.1 ≠ ij.2 then
            rho (holAt U (corner Θ x ij.1 ij.2) (Θ.perm ij.1) (Θ.perm ij.2)) else 0) := by
          simp only [rho_holAt_pull]
      _ = ∑ ij : Dir × Dir, ∑ x : Pt (Torus L), (if ij.1 ≠ ij.2 then
            rho (holAt U (corner Θ x ij.1 ij.2) (Θ.perm ij.1) (Θ.perm ij.2)) else 0) :=
          Finset.sum_comm
      _ = ∑ ij : Dir × Dir, ∑ y : Pt (Torus L), (if ij.1 ≠ ij.2 then
            rho (holAt U y (Θ.perm ij.1) (Θ.perm ij.2)) else 0) := by
          refine Finset.sum_congr rfl fun ij _ => ?_
          exact Fintype.sum_bijective _
            (Finite.injective_iff_bijective.mp (corner_injective Θ ij.1 ij.2)) _ _ fun x => rfl
      _ = ∑ y : Pt (Torus L), ∑ ij : Dir × Dir, (if ij.1 ≠ ij.2 then
            rho (holAt U y (Θ.perm ij.1) (Θ.perm ij.2)) else 0) := Finset.sum_comm
      _ = ∑ y : Pt (Torus L), ∑ ij : Dir × Dir,
            (if ij.1 ≠ ij.2 then rho (holAt U y ij.1 ij.2) else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          exact sum_ne_perm Θ.perm (fun i j => rho (holAt U y i j))
  linarith

end Invariance

/-! ## 2. The six plaquette terms and Wilson's action on a torus -/

section Terms

variable {N : ℕ}

/-- The six orientations of a plaquette. -/
abbrev Q := {ij : Dir × Dir // ij.1 < ij.2}

/-- The plaquette of orientation `q` at the origin of `ℤ⁴`. -/
def plq (q : Q) : Plaq ℤ := (0, q)

/-- The links of the plaquette `plq q`. -/
def pset (q : Q) : Finset (Link ℤ) := Finset.univ.image (Plaq.links (plq q))

theorem pset_inj : ∀ q q' : Q, pset q = pset q' → q = q' := by
  decide +kernel

/-- The plaquette term `ρ(U(p_q))` at the origin. -/
def rq (N : ℕ) (q : Q) (V : Field ℤ (SU N)) : ℝ := rho (hol V (plq q))

/-- The family `a_X`: `ρ(U(p_q))` when `X` is the set of links of `p_q`, and `0` otherwise. -/
def aW (N : ℕ) (X : Finset (Link ℤ)) (V : Field ℤ (SU N)) : ℝ :=
  ∑ q : Q, if X = pset q then rq N q V else 0

theorem aW_pset (q : Q) : aW N (pset q) = rq N q := by
  funext V
  unfold aW
  rw [Finset.sum_eq_single q]
  · simp
  · intro q' _ hq'
    rw [if_neg]
    exact fun h => hq' (pset_inj _ _ h.symm)
  · simp

theorem aW_of_not (X : Finset (Link ℤ)) (h : ∀ q, X ≠ pset q) : aW N X = fun _ => 0 := by
  funext V
  unfold aW
  exact Finset.sum_eq_zero fun q _ => if_neg (h q)

theorem mem_pset {q : Q} {e : Link ℤ} : e ∈ pset q ↔ ∃ k, Plaq.links (plq q) k = e := by
  simp [pset]

theorem hol_plq (V : Field ℤ (SU N)) (q : Q) :
    hol V (plq q) = V (Plaq.links (plq q) 0) * V (Plaq.links (plq q) 1) *
      (V (Plaq.links (plq q) 2))⁻¹ * (V (Plaq.links (plq q) 3))⁻¹ := rfl

theorem rq_dep (q : Q) : YMFlow.DependsOn (rq N q) (pset q : Set (Link ℤ)) := by
  intro U U' h
  have key : ∀ k, U (Plaq.links (plq q) k) = U' (Plaq.links (plq q) k) := fun k =>
    h _ (by simpa using mem_pset.mpr ⟨k, rfl⟩)
  unfold rq
  rw [hol_plq, hol_plq, key 0, key 1, key 2, key 3]

theorem aW_dep (X : Finset (Link ℤ)) : YMFlow.DependsOn (aW N X) (X : Set (Link ℤ)) := by
  intro U U' h
  unfold aW
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · subst hq
    exact rq_dep q U U' h
  · rfl

theorem aW_gauge (X : Finset (Link ℤ)) : GaugeInv (aW (N := N) X) := by
  intro g U
  unfold aW
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · unfold rq
    rw [hol_gaugeAct, rho_conj]
  · rfl

theorem tsum_aW (V : Field ℤ (SU N)) : ∑' X, aW N X V = ∑ q : Q, rq N q V := by
  unfold aW
  rw [Summable.tsum_finsetSum]
  · exact Finset.sum_congr rfl fun q _ => tsum_ite_eq _ _
  · intro q _
    exact (hasSum_ite_eq (pset q) (rq N q V)).summable.congr fun X => by
      simp

end Terms

section Torus

variable {N : ℕ}

theorem proj_add (L : ℕ+) (a b : Pt ℤ) : proj L (a + b) = proj L a + proj L b := by
  funext k
  simp [proj]

theorem proj_liftPt (L : ℕ+) (x : Pt (Torus L)) : proj L (liftPt x) = x := by
  funext k
  have : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  simp [proj, liftPt]

theorem proj_unit (L : ℕ+) (i : Dir) : proj L (unit i : Pt ℤ) = unit i := by
  funext k
  by_cases h : k = i <;> simp [proj, unit, h]

theorem hol_translate (L : ℕ+) (U : Field (Torus L) (SU N)) (x : Pt (Torus L)) (q : Q) :
    hol (translate (liftPt x) (periodic L U)) (plq q) = hol U (x, q) := by
  rw [hol_plq]
  have e : ∀ k, translate (liftPt x) (periodic L U) (Plaq.links (plq q) k) =
      U (Plaq.links (x, q) k) := by
    intro k
    fin_cases k <;>
      simp [translate, periodic, projLink, Plaq.links, plq, proj_add, proj_unit,
        proj_liftPt, add_comm]
  rw [e, e, e, e]
  rfl

theorem sum_torus (L : ℕ+) (U : Field (Torus L) (SU N)) :
    ∑ x : Pt (Torus L), ∑ q : Q, rq N q (translate (liftPt x) (periodic L U)) = wilsonAction U := by
  unfold wilsonAction rq
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hol_translate]

end Torus

/-! ## 3. Smoothness and uniform bounds of the plaquette term -/

section Smooth

open scoped Matrix.Norms.Frobenius ContDiff

variable {N : ℕ}

/-- The matrices of the four links of a plaquette, in the order of the holonomy. -/
abbrev MatV (N : ℕ) := Fin 4 → Matrix (Fin N) (Fin N) ℂ

/-- The plaquette term as a function of the matrices `M_k` of the field and of the Lie algebra elements `A_k`:
`1 - Re tr(e^{A₀}M₀ e^{A₁}M₁ (e^{A₂}M₂)* (e^{A₃}M₃)*)/N`. -/
def Gf (N : ℕ) (z : MatV N × (Fin 4 → Lie N)) : ℝ :=
  let g : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun k => NormedSpace.exp (z.2 k).mat * z.1 k
  1 - ((g 0 * g 1 * star (g 2) * star (g 3)).trace).re / N

theorem contDiff_Gf (N : ℕ) : ContDiff ℝ ∞ (Gf N) := by
  let Lm : Lie N →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := Lie.mat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Sm : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := star, map_add' := star_add, map_smul' := fun r x => by simp }
  let Tr : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ :=
    Complex.reLm ∘ₗ (Matrix.traceLinearMap (Fin N) ℝ ℂ)
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (NormedSpace.exp_analytic x).contDiffAt.of_le le_top
  have hg : ∀ k, ContDiff ℝ ∞ (fun z : MatV N × (Fin 4 → Lie N) => NormedSpace.exp (z.2 k).mat * z.1 k) := by
    intro k
    refine (hexp.comp (Lm.toContinuousLinearMap.contDiff.comp
      ((contDiff_apply ℝ _ k).comp contDiff_snd))).mul ((contDiff_apply ℝ _ k).comp contDiff_fst)
  have hs : ∀ k, ContDiff ℝ ∞ (fun z : MatV N × (Fin 4 → Lie N) =>
      star (NormedSpace.exp (z.2 k).mat * z.1 k)) := fun k =>
    Sm.toContinuousLinearMap.contDiff.comp (hg k)
  have hp := (((hg 0).mul (hg 1)).mul (hs 2)).mul (hs 3)
  exact contDiff_const.sub ((Tr.toContinuousLinearMap.contDiff.comp hp).div_const _)

/-- The link `k` of the plaquette `q` as an element of `pset q`. -/
def lk (q : Q) (k : Fin 4) : pset q := ⟨Plaq.links (plq q) k, mem_pset.mpr ⟨k, rfl⟩⟩

/-- The four coordinates of a field `a` on `pset q`. -/
def Lsel (N : ℕ) (q : Q) : (pset q → Lie N) →L[ℝ] (Fin 4 → Lie N) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (lk q k)

/-- The matrices of the field `U` on the links of the plaquette `q`. -/
def matU (q : Q) (U : Field ℤ (SU N)) : MatV N := fun k =>
  ((U (Plaq.links (plq q) k) : SU N) : Matrix (Fin N) (Fin N) ℂ)

theorem chart_rq (q : Q) (U : Field ℤ (SU N)) :
    chart (rq N q) (pset q) U = fun a => Gf N (matU q U, Lsel N q a) := by
  funext a
  have h : ∀ k, expMul (extendZero (pset q) a) U (Plaq.links (plq q) k) =
      expSU (a (lk q k)) * U (Plaq.links (plq q) k) := by
    intro k
    simp [expMul, extendZero, lk, mem_pset.mpr ⟨k, rfl⟩]
  unfold chart rq
  rw [hol_plq, h, h, h, h]
  rfl

theorem contDiff_chart (q : Q) (U : Field ℤ (SU N)) : ContDiff ℝ ∞ (chart (rq N q) (pset q) U) := by
  rw [chart_rq]
  exact (contDiff_Gf N).comp (contDiff_const.prodMk (Lsel N q).contDiff)

theorem isCk_rq (q : Q) : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (rq N q) (pset q) := fun U =>
  (contDiff_chart q U).contDiffAt

/-- Uniform bound of the derivatives of a smooth function of two variables over a compact set of parameters. -/
theorem uniform_bound {E1 E2 F : Type} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E1 × E2 → ℝ} (hG : ContDiff ℝ ∞ G) (L : F →L[ℝ] E2) {K : Set E1} (hK : IsCompact K) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m ∈ K, ‖iteratedFDeriv ℝ j (fun a : F => G (m, L a)) 0‖ ≤ B := by
  have hc : Continuous fun m : E1 => ‖iteratedFDeriv ℝ j G (m, 0)‖ :=
    (hG.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).comp
      (continuous_id.prodMk continuous_const) |>.norm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0 * max (‖(ContinuousLinearMap.inr ℝ E1 E2).comp L‖ ^ j) 1, by positivity, fun m hm => ?_⟩
  have e : (fun a : F => G (m, L a)) =
      (fun z : E1 × E2 => G (z + (m, 0))) ∘ ((ContinuousLinearMap.inr ℝ E1 E2).comp L) := by
    funext a
    simp
  have hf : ContDiff ℝ ∞ (fun z : E1 × E2 => G (z + (m, 0))) := hG.comp (contDiff_id.add contDiff_const)
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ hf 0 (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ‖iteratedFDeriv ℝ j G ((ContinuousLinearMap.inr ℝ E1 E2 ∘SL L) 0 + (m, 0))‖ ≤ max B 0 := by
    have := hB m hm
    rw [norm_norm] at this
    have h0 : (ContinuousLinearMap.inr ℝ E1 E2 ∘SL L) 0 + (m, 0) = (m, 0) := by simp
    rw [h0]
    exact this.trans (le_max_left _ _)
  exact mul_le_mul h1 (le_max_left _ _) (by positivity) (le_max_right _ _)

theorem bound_rq (q : Q) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U : Field ℤ (SU N), ‖derivX (rq N q) (pset q) U j‖ ≤ B := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin 4 =>
      (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ))) :=
    isCompact_univ_pi fun _ => isCompact_specialUnitaryGroup N
  obtain ⟨B, hB0, hB⟩ := uniform_bound (contDiff_Gf N) (Lsel N q) hK j
  refine ⟨B, hB0, fun U => ?_⟩
  unfold derivX
  rw [chart_rq]
  exact hB _ (fun k _ => (U (Plaq.links (plq q) k)).2)

theorem bound_all (N j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ q : Q, ∀ i ≤ j, ∀ U : Field ℤ (SU N),
    ‖derivX (rq N q) (pset q) U i‖ ≤ B := by
  choose B hB0 hB using fun (q : Q) (i : ℕ) => bound_rq (N := N) q i
  refine ⟨∑ q : Q, ∑ i ∈ Finset.range (j + 1), B q i,
    Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun i _ => hB0 q i, fun q i hi U => ?_⟩
  refine (hB q i U).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun q' => ∑ i ∈ Finset.range (j + 1), B q' i)
    (fun q' _ => Finset.sum_nonneg fun i _ => hB0 q' i) (Finset.mem_univ q))
  exact Finset.single_le_sum (f := fun i => B q i) (fun i _ => hB0 q i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- A uniform bound of the derivatives up to order `j` of every plaquette term. -/
def Bj (N j : ℕ) : ℝ := Classical.choose (bound_all N j)

theorem le_Bj (q : Q) {i j : ℕ} (hi : i ≤ j) (U : Field ℤ (SU N)) :
    ‖derivX (rq N q) (pset q) U i‖ ≤ Bj N j :=
  (Classical.choose_spec (bound_all N j)).2 q i hi U

theorem cNorm_aW (X : Finset (Link ℤ)) (j : ℕ) :
    cNorm (aW N X) X j ≤ ENNReal.ofReal (Bj N j) := by
  by_cases hX : ∃ q, X = pset q
  · obtain ⟨q, rfl⟩ := hX
    rw [aW_pset]
    refine iSup₂_le fun i hi => iSup_le fun U => ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
    exact ENNReal.ofReal_le_ofReal (le_Bj q hi' U)
  · push Not at hX
    rw [aW_of_not X hX]
    refine iSup₂_le fun i _ => iSup_le fun U => ?_
    have : derivX (fun _ : Field ℤ (SU N) => (0 : ℝ)) X U i = 0 := by
      unfold derivX chart
      simp
    have h0 : ‖derivX (fun _ : Field ℤ (SU N) => (0 : ℝ)) X U i‖₊ = 0 := by
      rw [this]; exact @nnnorm_zero ((↥X → Lie N) [×i]→L[ℝ] ℝ) _
    rw [h0]
    simp

theorem cNorm_aW_eq_zero (X : Finset (Link ℤ)) (h : ∀ q, X ≠ pset q) (j : ℕ) :
    cNorm (aW N X) X j = 0 := by
  rw [aW_of_not X h]
  refine le_antisymm (iSup₂_le fun i _ => iSup_le fun U => ?_) bot_le
  have : derivX (fun _ : Field ℤ (SU N) => (0 : ℝ)) X U i = 0 := by
    unfold derivX chart
    simp
  have h0 : ‖derivX (fun _ : Field ℤ (SU N) => (0 : ℝ)) X U i‖₊ = 0 := by
    rw [this]; exact @nnnorm_zero ((↥X → Lie N) [×i]→L[ℝ] ℝ) _
  rw [h0]
  simp

theorem dOrigin_pset : ∀ q : Q, dOrigin (pset q) ≤ 2 := by
  decide +kernel

theorem isCk_aW (X : Finset (Link ℤ)) : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (aW N X) X := by
  by_cases hX : ∃ q, X = pset q
  · obtain ⟨q, rfl⟩ := hX
    rw [aW_pset]
    exact isCk_rq q
  · push Not at hX
    rw [aW_of_not X hX]
    intro U
    exact contDiffAt_const

/-- The constants `C_j` of Wilson's family. -/
def CjW (N j : ℕ) : ℝ := 6 * Real.exp 1 * Bj N j

theorem summable_aW {c : ℝ} (hc : c ≤ 1 / 2) (j : ℕ) :
    (∑' X : Finset (Link ℤ), ENNReal.ofReal (Real.exp (c * dOrigin X)) * cNorm (aW N X) X j) ≤
      ENNReal.ofReal (CjW N j) := by
  classical
  have hsupp : ∀ X ∉ Finset.univ.image pset, ENNReal.ofReal (Real.exp (c * dOrigin X)) *
      cNorm (aW N X) X j = 0 := by
    intro X hX
    rw [cNorm_aW_eq_zero X (fun q h => hX (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, h.symm⟩)), mul_zero]
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun q _ q' _ h => pset_inj _ _ h)]
  have hterm : ∀ q : Q, ENNReal.ofReal (Real.exp (c * dOrigin (pset q))) * cNorm (aW N (pset q)) (pset q) j ≤
      ENNReal.ofReal (Real.exp 1 * Bj N j) := by
    intro q
    rw [ENNReal.ofReal_mul (Real.exp_pos 1).le]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (cNorm_aW _ j)
    have h2 : (dOrigin (pset q) : ℝ) ≤ 2 := by exact_mod_cast dOrigin_pset q
    have h0 : (0 : ℝ) ≤ dOrigin (pset q) := Nat.cast_nonneg _
    nlinarith
  refine (Finset.sum_le_sum fun q _ => hterm q).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hQ : Fintype.card Q = 6 := by decide +kernel
  have h6 : ENNReal.ofReal (CjW N j) = 6 * ENNReal.ofReal (Real.exp 1 * Bj N j) := by
    rw [CjW, mul_assoc, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hQ, h6]
  simp

end Smooth

section Family

variable {N : ℕ}

/-- Wilson's family `a_X`. -/
def wterms (N : ℕ) (c : ℝ) (Cj : ℕ → ℝ) (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hCj : ∀ j, CjW N j ≤ Cj j) :
    LocalTerms N c Cj where
  c_pos := hc
  a := aW N
  dep := aW_dep
  smooth := isCk_aW
  gauge := aW_gauge
  summable j := (summable_aW hc2 j).trans (ENNReal.ofReal_le_ofReal (hCj j))

theorem onTorus_wterms {c : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hCj : ∀ j, CjW N j ≤ Cj j)
    {L : ℕ+} (U : Field (Torus L) (SU N)) :
    (wterms N c Cj hc hc2 hCj).onTorus U = wilsonAction U := by
  unfold LocalTerms.onTorus
  change ∑ x : Pt (Torus L), ∑' X : Finset (Link ℤ), aW N X (translate (liftPt x) (periodic L U)) = _
  simp only [tsum_aW]
  exact sum_torus L U

end Family

/-! ## 4. Second jets of products of exponentials -/

section Jet

open scoped Matrix.Norms.Frobenius ContDiff

variable {N : ℕ}

/-- A matrix function with value `1`, first derivative `a` and second derivative `b` at `0`. -/
structure Jet (F : ℝ → Matrix (Fin N) (Fin N) ℂ) (a b : Matrix (Fin N) (Fin N) ℂ) : Prop where
  smooth : ContDiff ℝ 2 F
  zero : F 0 = 1
  d1 : deriv F 0 = a
  d2 : deriv (deriv F) 0 = b

theorem differentiable_deriv_of {F : ℝ → Matrix (Fin N) (Fin N) ℂ} (h : ContDiff ℝ 2 F) :
    Differentiable ℝ (deriv F) := by
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) F := by simpa [one_add_one_eq_two] using h
  have := (contDiff_succ_iff_deriv.mp h2).2.2
  exact this.differentiable (by norm_num)

theorem Jet.mul {F G : ℝ → Matrix (Fin N) (Fin N) ℂ} {a a' b b' : Matrix (Fin N) (Fin N) ℂ}
    (hF : Jet F a b) (hG : Jet G a' b') : Jet (fun t => F t * G t) (a + a') (b + b' + a * a' + a * a') := by
  have dF := hF.smooth.differentiable (by norm_num)
  have dG := hG.smooth.differentiable (by norm_num)
  have ddF := differentiable_deriv_of hF.smooth
  have ddG := differentiable_deriv_of hG.smooth
  have e1 : deriv (fun t => F t * G t) = fun t => deriv F t * G t + F t * deriv G t := by
    funext t
    exact deriv_mul (dF t) (dG t)
  refine ⟨hF.smooth.mul hG.smooth, by simp [hF.zero, hG.zero], ?_, ?_⟩
  · rw [e1]; simp [hF.zero, hG.zero, hF.d1, hG.d1]
  · rw [e1]
    have h1 : HasDerivAt (fun t => deriv F t * G t) (deriv (deriv F) 0 * G 0 + deriv F 0 * deriv G 0) 0 :=
      ((ddF 0).hasDerivAt.mul (dG 0).hasDerivAt)
    have h2 : HasDerivAt (fun t => F t * deriv G t) (deriv F 0 * deriv G 0 + F 0 * deriv (deriv G) 0) 0 :=
      ((dF 0).hasDerivAt.mul (ddG 0).hasDerivAt)
    have h3 : HasDerivAt (fun t => deriv F t * G t + F t * deriv G t) _ 0 := h1.add h2
    refine h3.deriv.trans ?_
    simp [hF.zero, hG.zero, hF.d1, hG.d1, hF.d2, hG.d2]
    abel

theorem jet_exp (W : Matrix (Fin N) (Fin N) ℂ) : Jet (fun t : ℝ => NormedSpace.exp (t • W)) W (W * W) := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • W)) (NormedSpace.exp (t • W) * W) t := by
    intro t
    simpa using! hasDerivAt_exp_smul_const W t
  have hd : deriv (fun t : ℝ => NormedSpace.exp (t • W)) = fun t => NormedSpace.exp (t • W) * W :=
    funext fun t => (h1 t).deriv
  refine ⟨?_, by simp, ?_, ?_⟩
  · have hexp : ContDiff ℝ 2 (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      exact (NormedSpace.exp_analytic x).contDiffAt.of_le le_top
    exact hexp.comp (contDiff_id.smul contDiff_const)
  · rw [hd]; simp
  · rw [hd]
    exact ((h1 0).mul_const W).deriv.trans (by simp)

theorem jet_four (W0 W1 W2 W3 : Matrix (Fin N) (Fin N) ℂ) :
    ∃ b, Jet (fun t : ℝ => NormedSpace.exp (t • W0) * NormedSpace.exp (t • W1) *
        NormedSpace.exp (t • W2) * NormedSpace.exp (t • W3)) (W0 + W1 + W2 + W3) b ∧
      b.trace = ((W0 + W1 + W2 + W3) * (W0 + W1 + W2 + W3)).trace := by
  refine ⟨_, ((((jet_exp W0).mul (jet_exp W1)).mul (jet_exp W2)).mul (jet_exp W3)), ?_⟩
  simp only [mul_add, add_mul, Matrix.trace_add]
  rw [Matrix.trace_mul_comm W1 W0, Matrix.trace_mul_comm W2 W0, Matrix.trace_mul_comm W3 W0,
    Matrix.trace_mul_comm W2 W1, Matrix.trace_mul_comm W3 W1, Matrix.trace_mul_comm W3 W2]
  ring

end Jet

/-! ## 5. The second derivative along a line -/

section Line

open scoped Matrix.Norms.Frobenius ContDiff

variable {N : ℕ}

/-- The curl of a field on the links of the plaquette `q`. -/
def curlL (q : Q) (v : pset q → Lie N) : Lie N := v (lk q 0) + v (lk q 1) - v (lk q 2) - v (lk q 3)

theorem normSq_lie (X : Lie N) : ‖X‖ ^ 2 = -((X.mat * X.mat).trace).re / N := by
  rw [← real_inner_self_eq_norm_sq]
  rfl

/-- The real part of the trace as a continuous linear map. -/
def trRe (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  (Complex.reLm ∘ₗ (Matrix.traceLinearMap (Fin N) ℝ ℂ)).toContinuousLinearMap

theorem trRe_apply (M : Matrix (Fin N) (Fin N) ℂ) : trRe N M = (M.trace).re := rfl

theorem deriv2_trRe {P : ℝ → Matrix (Fin N) (Fin N) ℂ} (hP : ContDiff ℝ 2 P) (c : ℝ) :
    deriv (deriv (fun t => 1 - trRe N (P t) / c)) 0 = -(trRe N (deriv (deriv P) 0)) / c := by
  have dP := hP.differentiable (by norm_num)
  have ddP := differentiable_deriv_of hP
  have h1 : ∀ t, HasDerivAt (fun t => 1 - trRe N (P t) / c) (-(trRe N (deriv P t)) / c) t := by
    intro t
    have := (((trRe N).hasFDerivAt.comp_hasDerivAt t (dP t).hasDerivAt).div_const c).const_sub 1
    rw [neg_div]
    exact this
  have hd : deriv (fun t => 1 - trRe N (P t) / c) = fun t => -(trRe N (deriv P t)) / c :=
    funext fun t => (h1 t).deriv
  rw [hd]
  have := (((trRe N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (ddP 0).hasDerivAt).neg).div_const c
  exact this.deriv

theorem line_second (q : Q) (v : pset q → Lie N) :
    deriv (deriv (fun t : ℝ => Gf N (1, Lsel N q (t • v)))) 0 = ‖curlL q v‖ ^ 2 := by
  obtain ⟨b, hb, htr⟩ := jet_four (v (lk q 0)).mat (v (lk q 1)).mat (-(v (lk q 2)).mat) (-(v (lk q 3)).mat)
  have e : (fun t : ℝ => Gf N (1, Lsel N q (t • v))) = fun t : ℝ => 1 - trRe N (
      NormedSpace.exp (t • (v (lk q 0)).mat) * NormedSpace.exp (t • (v (lk q 1)).mat) *
      NormedSpace.exp (t • (-(v (lk q 2)).mat)) * NormedSpace.exp (t • (-(v (lk q 3)).mat))) / N := by
    funext t
    have hst : ∀ X : Lie N, star (NormedSpace.exp (t • X.mat)) = NormedSpace.exp (t • (-X.mat)) := by
      intro X
      have h : star X.mat = -X.mat := (X : ↥(lieSub N)).2.1
      rw [NormedSpace.star_exp, star_smul, star_trivial, h]
    unfold Gf
    simp only [Pi.one_apply, mul_one]
    rw [← hst (v (lk q 2)), ← hst (v (lk q 3))]
    rfl
  have hS : (v (lk q 0)).mat + (v (lk q 1)).mat + -(v (lk q 2)).mat + -(v (lk q 3)).mat =
      (curlL q v).mat := by
    unfold curlL
    simp only [sub_eq_add_neg]
    rfl
  rw [e, deriv2_trRe hb.smooth, hb.d2, trRe_apply, htr, hS, normSq_lie]

theorem le_inf (m : ℕ) : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem deriv2_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (v : E) :
    deriv (deriv (fun t : ℝ => f (t • v))) 0 = fderiv ℝ (fderiv ℝ f) 0 v v := by
  have hd : Differentiable ℝ f := hf.differentiable (by exact_mod_cast ENat.top_ne_zero)
  have hdd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by rw [one_add_one_eq_two]; exact le_inf 2)).differentiable (by norm_num)
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f (t • v) v) t := by
    intro t
    have h := ((hasDerivAt_id t).smul_const v)
    exact ((hd (t • v)).hasFDerivAt.comp_hasDerivAt t h).congr_deriv (by simp)
  have e : deriv (fun t : ℝ => f (t • v)) = fun t => fderiv ℝ f (t • v) v := funext fun t => (h1 t).deriv
  rw [e]
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (t • v)) (fderiv ℝ (fderiv ℝ f) 0 v) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v)
    exact ((hdd (0 • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_deriv (by simp)
  exact (h2.clm_apply (hasDerivAt_const (0 : ℝ) v)).deriv.trans (by simp)

theorem hess_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (v w : E) :
    fderiv ℝ (fderiv ℝ f) 0 v w = fderiv ℝ (fderiv ℝ f) 0 w v := by
  have hat : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt
  exact (ContDiffAt.isSymmSndFDerivAt hat (by simpa [minSmoothness_of_isRCLikeNormedField] using le_inf 2)) v w

theorem curlL_add (q : Q) (v w : pset q → Lie N) : curlL q (v + w) = curlL q v + curlL q w := by
  unfold curlL
  simp only [Pi.add_apply]
  abel

theorem matU_one (q : Q) : matU q (1 : Field ℤ (SU N)) = 1 := by
  funext k
  rfl

theorem hess_chart (q : Q) (v w : pset q → Lie N) :
    iteratedFDeriv ℝ 2 (chart (rq N q) (pset q) 1) 0 ![v, w] = inner ℝ (curlL q v) (curlL q w) := by
  have hf : ContDiff ℝ ∞ (chart (rq N q) (pset q) (1 : Field ℤ (SU N))) := contDiff_chart q 1
  have hq : ∀ u : pset q → Lie N,
      fderiv ℝ (fderiv ℝ (chart (rq N q) (pset q) (1 : Field ℤ (SU N)))) 0 u u = ‖curlL q u‖ ^ 2 := by
    intro u
    rw [← deriv2_line hf u, ← line_second q u, chart_rq, matU_one]
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := hq (v + w)
  have h2 := hq v
  have h3 := hq w
  have h4 := hess_symm hf w v
  have h5 : fderiv ℝ (fderiv ℝ (chart (rq N q) (pset q) (1 : Field ℤ (SU N)))) 0 (v + w) (v + w) =
      fderiv ℝ (fderiv ℝ (chart (rq N q) (pset q) (1 : Field ℤ (SU N)))) 0 v v +
      fderiv ℝ (fderiv ℝ (chart (rq N q) (pset q) (1 : Field ℤ (SU N)))) 0 v w +
      fderiv ℝ (fderiv ℝ (chart (rq N q) (pset q) (1 : Field ℤ (SU N)))) 0 w v +
      fderiv ℝ (fderiv ℝ (chart (rq N q) (pset q) (1 : Field ℤ (SU N)))) 0 w w := by
    simp only [map_add, add_apply]
    ring
  rw [h5, h2, h3, h4, curlL_add, norm_add_sq_real] at h1
  linarith

end Line

/-! ## 6. The kernel is `curl* curl` -/

section Kernel

variable {N : ℕ}

/-- The signs of the four links in `curl`. -/
def sgnK : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- The coefficient of the link `l` in the curl at the plaquette `q` at the origin. -/
def cf (q : Q) (l : Link ℤ) : ℝ := ∑ k : Fin 4, if Plaq.links (plq q) k = l then sgnK k else 0

theorem links_inj : ∀ q : Q, ∀ k k' : Fin 4, Plaq.links (plq q) k = Plaq.links (plq q) k' → k = k' := by
  decide +kernel

theorem cf_links (q : Q) (k : Fin 4) : cf q (Plaq.links (plq q) k) = sgnK k := by
  unfold cf
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    rw [if_neg]
    exact fun h => hk' (links_inj q _ _ h)
  · simp

theorem cf_of_not (q : Q) (l : Link ℤ) (h : ∀ k, Plaq.links (plq q) k ≠ l) : cf q l = 0 := by
  unfold cf
  exact Finset.sum_eq_zero fun k _ => if_neg (h k)

theorem curlL_single (q : Q) (l : pset q) (X : Lie N) :
    curlL q (Pi.single l X) = cf q l.1 • X := by
  obtain ⟨k0, hk0⟩ := mem_pset.mp l.2
  have hl : l = lk q k0 := Subtype.ext hk0.symm
  subst hl
  have hs : ∀ k, (Pi.single (lk q k0) X : pset q → Lie N) (lk q k) = if k = k0 then X else 0 := by
    intro k
    rw [Pi.single_apply]
    by_cases h : k = k0
    · simp [h]
    · have : lk q k ≠ lk q k0 := fun hh => h (links_inj q _ _ (congrArg Subtype.val hh))
      simp [this, h]
  show curlL q _ = cf q (Plaq.links (plq q) k0) • X
  rw [cf_links]
  unfold curlL
  rw [hs, hs, hs, hs]
  fin_cases k0 <;> simp [sgnK]

/-- The kernel of `curl* curl`: `K(e,e') = ∑_p c_p(e) c_p(e')` over the plaquettes `p = (x, q)`. -/
def Kc (e e' : Link ℤ) : ℝ := ∑' z : Pt ℤ × Q, cf z.2 (e.1 - z.1, e.2) * cf z.2 (e'.1 - z.1, e'.2)

theorem mem_of_cf_ne {q : Q} {l : Link ℤ} (h : cf q l ≠ 0) : l ∈ pset q := by
  by_contra hl
  exact h (cf_of_not q l fun k hk => hl (mem_pset.mpr ⟨k, hk⟩))

theorem hessTerm_val {c : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hCj : ∀ j, CjW N j ≤ Cj j)
    (e e' : Link ℤ) (X' Y' : Lie N) (x : Pt ℤ) (q : Q)
    (h1 : (e.1 - x, e.2) ∈ pset q) (h2 : (e'.1 - x, e'.2) ∈ pset q) :
    (wterms N c Cj hc hc2 hCj).hessTerm e e' X' Y' ⟨(x, pset q), h1, h2⟩ =
      (cf q (e.1 - x, e.2) * cf q (e'.1 - x, e'.2)) * inner ℝ X' Y' := by
  unfold LocalTerms.hessTerm
  change derivX (aW N (pset q)) (pset q) 1 2 _ = _
  rw [aW_pset]
  unfold derivX
  rw [hess_chart, curlL_single, curlL_single, real_inner_smul_left, real_inner_smul_right]
  ring

theorem hessTerm_of_not {c : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hCj : ∀ j, CjW N j ≤ Cj j)
    (e e' : Link ℤ) (X' Y' : Lie N) (t : LocalTerms.HessIdx e e') (h : ∀ q, t.1.2 ≠ pset q) :
    (wterms N c Cj hc hc2 hCj).hessTerm e e' X' Y' t = 0 := by
  unfold LocalTerms.hessTerm
  change derivX (aW N t.1.2) t.1.2 1 2 _ = _
  rw [aW_of_not _ h]
  unfold derivX chart
  simp

theorem hessian_wterms {c : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hCj : ∀ j, CjW N j ≤ Cj j)
    (e e' : Link ℤ) (X' Y' : Lie N) :
    (wterms N c Cj hc hc2 hCj).hessian e e' X' Y' = Kc e e' * inner ℝ X' Y' := by
  classical
  unfold LocalTerms.hessian Kc
  rw [← tsum_mul_right]
  set g : Pt ℤ × Q → ℝ := fun z => (cf z.2 (e.1 - z.1, e.2) * cf z.2 (e'.1 - z.1, e'.2)) * inner ℝ X' Y'
    with hg
  have hmem : ∀ z : Function.support g, (e.1 - z.1.1, e.2) ∈ pset z.1.2 ∧ (e'.1 - z.1.1, e'.2) ∈ pset z.1.2 := by
    intro z
    have hz : g z.1 ≠ 0 := z.2
    have : cf z.1.2 (e.1 - z.1.1, e.2) * cf z.1.2 (e'.1 - z.1.1, e'.2) ≠ 0 := fun h0 => hz (by simp [hg, h0])
    exact ⟨mem_of_cf_ne (left_ne_zero_of_mul this), mem_of_cf_ne (right_ne_zero_of_mul this)⟩
  refine tsum_eq_tsum_of_ne_zero_bij (g := g) (fun z => ⟨(z.1.1, pset z.1.2), hmem z⟩) ?_ ?_ ?_
  · intro z z' h
    have h' := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at h'
    exact Subtype.ext (Prod.ext h'.1 (pset_inj _ _ h'.2))
  · intro t ht
    rcases t with ⟨⟨x, X⟩, h1, h2⟩
    by_cases hX : ∃ q, X = pset q
    · obtain ⟨q, rfl⟩ := hX
      have hv := hessTerm_val hc hc2 hCj e e' X' Y' x q h1 h2
      have hgz : g (x, q) ≠ 0 := by
        have : (wterms N c Cj hc hc2 hCj).hessTerm e e' X' Y' ⟨(x, pset q), h1, h2⟩ ≠ 0 := ht
        rw [hv] at this
        exact this
      exact ⟨⟨(x, q), hgz⟩, rfl⟩
    · push Not at hX
      exact absurd (hessTerm_of_not hc hc2 hCj e e' X' Y' _ hX) ht
  · intro z
    exact hessTerm_val hc hc2 hCj e e' X' Y' z.1.1 z.1.2 (hmem z).1 (hmem z).2

theorem fin_zero_ne_one (n : ℕ) : (0 : Fin (n + 2)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- A nonzero element of the Lie algebra. -/
def Xdemo (n : ℕ) : Lie (n + 2) :=
  ⟨Matrix.of fun a b => if a = 0 ∧ b = 1 then (1 : ℂ) else if a = 1 ∧ b = 0 then -1 else 0, by
    have h01 := fin_zero_ne_one n
    have h10 := h01.symm
    constructor
    · ext a b
      simp only [Matrix.star_apply, Matrix.of_apply, Matrix.neg_apply]
      by_cases ha0 : a = 0 <;> by_cases ha1 : a = 1 <;> by_cases hb0 : b = 0 <;> by_cases hb1 : b = 1 <;>
        simp [ha0, ha1, hb0, hb1, h01, h10]
    · simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      have : ¬ (x = 0 ∧ x = 1) := fun h => h01 (h.1.symm.trans h.2)
      have : ¬ (x = 1 ∧ x = 0) := fun h => h01 (h.2.symm.trans h.1)
      simp [*]⟩

theorem finrank_lie_pos (n : ℕ) : 0 < Module.finrank ℝ (Lie (n + 2)) := by
  refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨Xdemo n, fun h => ?_⟩
  have h0 : (Xdemo n).mat = 0 := by rw [h]; rfl
  have := congrFun (congrFun h0 0) 1
  simp [Xdemo, Lie.mat] at this

theorem kernel_wterms (n : ℕ) {c : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (hCj : ∀ j, CjW (n + 2) j ≤ Cj j) (e e' : Link ℤ) :
    (wterms (n + 2) c Cj hc hc2 hCj).kernel e e' = Kc e e' := by
  unfold LocalTerms.kernel scalarPart
  simp only [hessian_wterms]
  have h1 : ∀ a, inner ℝ (stdOrthonormalBasis ℝ (Lie (n + 2)) a) (stdOrthonormalBasis ℝ (Lie (n + 2)) a) = 1 := by
    intro a
    rw [real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ (Lie (n + 2))).orthonormal.1 a]
    simp
  simp only [h1, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := (Nat.cast_pos (α := ℝ)).mpr (finrank_lie_pos n)
  field_simp

end Kernel

/-! ## 7. The quadratic form -/

section Quad

theorem links_shift (x : Pt ℤ) (q : Q) (k : Fin 4) :
    Plaq.links (x, q) k = ((Plaq.links (plq q) k).1 + x, (Plaq.links (plq q) k).2) := by
  fin_cases k <;> simp [Plaq.links, plq, add_comm]

theorem cf_shift (q : Q) (x : Pt ℤ) (e : Link ℤ) :
    cf q (e.1 - x, e.2) = ∑ k : Fin 4, if Plaq.links (x, q) k = e then sgnK k else 0 := by
  unfold cf
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [links_shift x q k]
  have : (Plaq.links (plq q) k = (e.1 - x, e.2)) ↔
      (((Plaq.links (plq q) k).1 + x, (Plaq.links (plq q) k).2) = e) := by
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      rw [← h]
      simp
  exact if_congr this rfl rfl

theorem curl_eq (A : Link ℤ →₀ ℝ) (x : Pt ℤ) (q : Q) :
    curl (⇑A) (x, q) = ∑ e ∈ A.support, A e * cf q (e.1 - x, e.2) := by
  have h1 : ∀ k : Fin 4, ∑ e ∈ A.support, A e * (if Plaq.links (x, q) k = e then sgnK k else 0) =
      sgnK k * A (Plaq.links (x, q) k) := by
    intro k
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    by_cases h : Plaq.links (x, q) k ∈ A.support
    · rw [if_pos h]; ring
    · rw [if_neg h, Finsupp.notMem_support_iff.mp h]; ring
  have h2 : curl (⇑A) (x, q) = ∑ k : Fin 4, sgnK k * A (Plaq.links (x, q) k) := by
    simp only [Fin.sum_univ_four, sgnK]
    simp [curl, Plaq.links]
    ring
  rw [h2]
  simp only [← h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cf_shift, Finset.mul_sum]

theorem summable_cc (e e' : Link ℤ) :
    Summable fun z : Pt ℤ × Q => cf z.2 (e.1 - z.1, e.2) * cf z.2 (e'.1 - z.1, e'.2) := by
  classical
  refine summable_of_ne_finset_zero (s := (Finset.univ : Finset (Fin 4 × Q)).image
    fun kq => (e.1 - (Plaq.links (plq kq.2) kq.1).1, kq.2)) fun z hz => ?_
  by_contra hne
  have h1 : cf z.2 (e.1 - z.1, e.2) ≠ 0 := left_ne_zero_of_mul hne
  obtain ⟨k, hk⟩ := mem_pset.mp (mem_of_cf_ne h1)
  apply hz
  rw [Finset.mem_image]
  refine ⟨(k, z.2), Finset.mem_univ _, ?_⟩
  have : (Plaq.links (plq z.2) k).1 = e.1 - z.1 := by rw [hk]
  ext1
  · simp [this]
  · rfl

theorem quad_Kc (A : Link ℤ →₀ ℝ) : Kern.quad Kc A = curlSq A := by
  unfold Kern.quad
  rw [curlSq_eq_tsum]
  have hs : ∀ e e' : Link ℤ, Summable fun z : Pt ℤ × Q =>
      A e * (cf z.2 (e.1 - z.1, e.2) * cf z.2 (e'.1 - z.1, e'.2)) * A e' := fun e e' => by
    have := (summable_cc e e').mul_left (A e * A e')
    refine this.congr fun z => by ring
  have h1 : ∀ e e' : Link ℤ, A e * Kc e e' * A e' =
      ∑' z : Pt ℤ × Q, A e * (cf z.2 (e.1 - z.1, e.2) * cf z.2 (e'.1 - z.1, e'.2)) * A e' := by
    intro e e'
    unfold Kc
    rw [← tsum_mul_left, ← tsum_mul_right]
  simp only [h1]
  have h2 : ∀ e ∈ A.support, ∑ e' ∈ A.support, ∑' z : Pt ℤ × Q,
      A e * (cf z.2 (e.1 - z.1, e.2) * cf z.2 (e'.1 - z.1, e'.2)) * A e' =
      ∑' z : Pt ℤ × Q, ∑ e' ∈ A.support,
        A e * (cf z.2 (e.1 - z.1, e.2) * cf z.2 (e'.1 - z.1, e'.2)) * A e' :=
    fun e _ => (Summable.tsum_finsetSum fun e' _ => hs e e').symm
  rw [Finset.sum_congr rfl h2]
  rw [← Summable.tsum_finsetSum fun e _ => summable_sum fun e' _ => hs e e']
  refine tsum_congr fun z => ?_
  rw [curl_eq, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  ring

end Quad

/-! ## 8. The symbol -/

section Symbol

theorem tsum_prod_Q {α : Type} [AddCommGroup α] [TopologicalSpace α] [IsTopologicalAddGroup α] [T2Space α]
    (f : Pt ℤ × Q → α) (hs : (Function.support f).Finite) :
    ∑' z, f z = ∑ q : Q, ∑' x : Pt ℤ, f (x, q) := by
  classical
  have hsum : Summable f := summable_of_ne_finset_zero (s := hs.toFinset) fun z hz => by
    by_contra h
    exact hz (hs.mem_toFinset.mpr h)
  have hsum' : Summable (f ∘ (Equiv.prodComm Q (Pt ℤ))) := (Equiv.summable_iff _).mpr hsum
  have hfib : ∀ q : Q, Summable fun x : Pt ℤ => f (x, q) := fun q =>
    summable_of_ne_finset_zero (s := (hs.toFinset.image Prod.fst)) fun x hx => by
      by_contra h
      exact hx (Finset.mem_image.mpr ⟨(x, q), hs.mem_toFinset.mpr h, rfl⟩)
  have e1 : ∑' z, f z = ∑' p : Q × Pt ℤ, f (p.2, p.1) := ((Equiv.prodComm Q (Pt ℤ)).tsum_eq f).symm
  rw [e1, Summable.tsum_prod' (f := fun p : Q × Pt ℤ => f (p.2, p.1)) hsum' (fun q => hfib q), tsum_fintype]

/-- The base point of the link `k` of the plaquette `q`. -/
def offK (q : Q) (k : Fin 4) : Pt ℤ := (Plaq.links (plq q) k).1

/-- The direction of the link `k` of the plaquette `q`. -/
def dirK (q : Q) (k : Fin 4) : Dir := (Plaq.links (plq q) k).2

theorem cc_support (e e' : Link ℤ) :
    (Function.support fun z : Pt ℤ × Q => cf z.2 (e.1 - z.1, e.2) * cf z.2 (e'.1 - z.1, e'.2)).Finite := by
  classical
  refine Set.Finite.subset (Finset.univ.image fun kq : Fin 4 × Q => (e.1 - offK kq.2 kq.1, kq.2)).finite_toSet
    fun z hz => ?_
  have h1 : cf z.2 (e.1 - z.1, e.2) ≠ 0 := left_ne_zero_of_mul hz
  obtain ⟨k, hk⟩ := mem_pset.mp (mem_of_cf_ne h1)
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
  refine ⟨(k, z.2), ?_⟩
  have : offK z.2 k = e.1 - z.1 := by unfold offK; rw [hk]
  ext1
  · simp [this]
  · rfl

theorem tsum_single_term (q : Q) (k k' : Fin 4) (e e' : Link ℤ) (a b : ℝ) :
    ∑' x : Pt ℤ, (if Plaq.links (plq q) k = (e.1 - x, e.2) then a else 0) *
        (if Plaq.links (plq q) k' = (e'.1 - x, e'.2) then b else 0) =
      (if dirK q k = e.2 then a else 0) *
        (if Plaq.links (plq q) k' = (e'.1 - e.1 + offK q k, e'.2) then b else 0) := by
  rw [tsum_eq_single (e.1 - offK q k)]
  · have h1 : (Plaq.links (plq q) k = (e.1 - (e.1 - offK q k), e.2)) ↔ dirK q k = e.2 := by
      unfold offK dirK
      rw [Prod.ext_iff]
      simp
    have h2 : e'.1 - (e.1 - offK q k) = e'.1 - e.1 + offK q k := by abel
    rw [h2]
    simp only [h1]
  · intro x hx
    rw [if_neg, zero_mul]
    intro h
    apply hx
    have := congrArg Prod.fst h
    simp only [] at this
    have h3 : offK q k = e.1 - x := this
    rw [h3]
    abel

theorem Kc_closed (e e' : Link ℤ) : Kc e e' = ∑ q : Q, ∑ k : Fin 4, ∑ k' : Fin 4,
    (if dirK q k = e.2 then sgnK k else 0) *
      (if Plaq.links (plq q) k' = (e'.1 - e.1 + offK q k, e'.2) then sgnK k' else 0) := by
  classical
  unfold Kc
  rw [tsum_prod_Q _ (cc_support e e')]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [cf, Finset.sum_mul_sum]
  have hfin : ∀ k k' : Fin 4, Summable fun x : Pt ℤ => (if Plaq.links (plq q) k = (e.1 - x, e.2) then sgnK k else 0) *
        (if Plaq.links (plq q) k' = (e'.1 - x, e'.2) then sgnK k' else 0) := by
    intro k k'
    refine summable_of_ne_finset_zero (s := {e.1 - offK q k}) fun x hx => ?_
    rw [if_neg, zero_mul]
    intro h
    apply hx
    have := congrArg Prod.fst h
    have h3 : offK q k = e.1 - x := this
    simp only [Finset.mem_singleton]
    rw [h3]
    abel
  rw [Summable.tsum_finsetSum fun k _ => summable_sum fun k' _ => hfin k k']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Summable.tsum_finsetSum fun k' _ => hfin k k']
  exact Finset.sum_congr rfl fun k' _ => tsum_single_term q k k' e e' _ _

/-- The plane wave `e^{i k·z}`. -/
def planeW (k : Dir → ℝ) (z : Pt ℤ) : ℂ := Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ))

theorem symbol_term (k : Dir → ℝ) (q : Q) (kk k' : Fin 4) (i i' : Dir) :
    ∑' z : Pt ℤ, (((if dirK q kk = i then sgnK kk else 0) *
      (if Plaq.links (plq q) k' = (z - 0 + offK q kk, i') then sgnK k' else 0) : ℝ) : ℂ) * planeW k z =
    (((if dirK q kk = i then sgnK kk else 0) * (if dirK q k' = i' then sgnK k' else 0) : ℝ) : ℂ) *
      planeW k (offK q k' - offK q kk) := by
  rw [tsum_eq_single (offK q k' - offK q kk)]
  · have h1 : (Plaq.links (plq q) k' = (offK q k' - offK q kk - 0 + offK q kk, i')) ↔ dirK q k' = i' := by
      unfold offK dirK
      rw [Prod.ext_iff]
      simp
    simp only [h1]
  · intro z hz
    have : (if Plaq.links (plq q) k' = (z - 0 + offK q kk, i') then sgnK k' else 0) = 0 := by
      rw [if_neg]
      intro h
      apply hz
      have h3 : offK q k' = z - 0 + offK q kk := congrArg Prod.fst h
      rw [h3]
      abel
    rw [this]
    simp

theorem symbol_summable (k : Dir → ℝ) (q : Q) (kk k' : Fin 4) (i i' : Dir) :
    Summable fun z : Pt ℤ => (((if dirK q kk = i then sgnK kk else 0) *
      (if Plaq.links (plq q) k' = (z - 0 + offK q kk, i') then sgnK k' else 0) : ℝ) : ℂ) * planeW k z := by
  refine summable_of_ne_finset_zero (s := {offK q k' - offK q kk}) fun z hz => ?_
  have : (if Plaq.links (plq q) k' = (z - 0 + offK q kk, i') then sgnK k' else 0) = 0 := by
    rw [if_neg]
    intro h
    apply hz
    have h3 : offK q k' = z - 0 + offK q kk := congrArg Prod.fst h
    simp only [Finset.mem_singleton]
    rw [h3]
    abel
  rw [this]
  simp

theorem symbol_closed (n : ℕ) {c : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (hCj : ∀ j, CjW (n + 2) j ≤ Cj j) (k : Dir → ℝ) (i i' : Dir) :
    (wterms (n + 2) c Cj hc hc2 hCj).symbol k i i' = ∑ q : Q, ∑ kk : Fin 4, ∑ k' : Fin 4,
      (((if dirK q kk = i then sgnK kk else 0) * (if dirK q k' = i' then sgnK k' else 0) : ℝ) : ℂ) *
        planeW k (offK q k' - offK q kk) := by
  unfold LocalTerms.symbol
  simp only [Matrix.of_apply, kernel_wterms n hc hc2 hCj, Kc_closed]
  have h1 : ∀ z : Pt ℤ, (((∑ q : Q, ∑ kk : Fin 4, ∑ k' : Fin 4,
      (if dirK q kk = (((0 : Pt ℤ), i) : Link ℤ).2 then sgnK kk else 0) *
        (if Plaq.links (plq q) k' = ((z, i').1 - ((0 : Pt ℤ), i).1 + offK q kk, (z, i').2) then sgnK k' else 0) : ℝ)) : ℂ) *
      Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ)) =
      ∑ q : Q, ∑ kk : Fin 4, ∑ k' : Fin 4, (((if dirK q kk = i then sgnK kk else 0) *
        (if Plaq.links (plq q) k' = (z - 0 + offK q kk, i') then sgnK k' else 0) : ℝ) : ℂ) * planeW k z := by
    intro z
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [Finset.sum_mul]
    rfl
  simp only [h1]
  rw [Summable.tsum_finsetSum fun q _ => summable_sum fun kk _ => summable_sum fun k' _ =>
    symbol_summable k q kk k' i i']
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Summable.tsum_finsetSum fun kk _ => summable_sum fun k' _ => symbol_summable k q kk k' i i']
  refine Finset.sum_congr rfl fun kk _ => ?_
  rw [Summable.tsum_finsetSum fun k' _ => symbol_summable k q kk k' i i']
  exact Finset.sum_congr rfl fun k' _ => symbol_term k q kk k' i i'

/-- The six orientations. -/
def q01 : Q := ⟨(0, 1), by decide⟩
def q02 : Q := ⟨(0, 2), by decide⟩
def q03 : Q := ⟨(0, 3), by decide⟩
def q12 : Q := ⟨(1, 2), by decide⟩
def q13 : Q := ⟨(1, 3), by decide⟩
def q23 : Q := ⟨(2, 3), by decide⟩

theorem univ_Q : (Finset.univ : Finset Q) = {q01, q02, q03, q12, q13, q23} := by
  decide +kernel

theorem sum_Q {M : Type} [AddCommMonoid M] (F : Q → M) :
    ∑ q, F q = F q01 + F q02 + F q03 + F q12 + F q13 + F q23 := by
  rw [univ_Q]
  have h : ∀ a b : Q, a ≠ b → a ∉ ({b} : Finset Q) := by
    intro a b h; simpa using h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

theorem conj_expI (x : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * x)) = Complex.exp (-(Complex.I * x)) := by
  rw [← Complex.exp_conj]
  simp

theorem normSq_expI (x : ℝ) :
    (Complex.normSq (Complex.exp (Complex.I * x) - 1) : ℂ) =
      (Complex.exp (Complex.I * x) - 1) * (Complex.exp (-(Complex.I * x)) - 1) := by
  rw [Complex.normSq_eq_conj_mul_self, map_sub, conj_expI, map_one]
  ring

theorem planeW_sub (k : Dir → ℝ) (z1 z2 : Pt ℤ) :
    planeW k (z1 - z2) = planeW k z1 * (starRingEnd ℂ) (planeW k z2) := by
  unfold planeW
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal, map_intCast, Pi.sub_apply, Int.cast_sub]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The amplitude of the plaquette `q` in the direction `i`. -/
def amp (k : Dir → ℝ) (q : Q) (i : Dir) : ℂ :=
  ∑ kk : Fin 4, (((if dirK q kk = i then sgnK kk else 0 : ℝ)) : ℂ) * planeW k (offK q kk)

theorem sum_amp (k : Dir → ℝ) (q : Q) (i i' : Dir) :
    ∑ kk : Fin 4, ∑ k' : Fin 4,
      (((if dirK q kk = i then sgnK kk else 0) * (if dirK q k' = i' then sgnK k' else 0) : ℝ) : ℂ) *
        planeW k (offK q k' - offK q kk) = (starRingEnd ℂ) (amp k q i) * amp k q i' := by
  unfold amp
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun kk _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [planeW_sub]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

theorem planeW_zero (k : Dir → ℝ) : planeW k 0 = 1 := by
  simp [planeW]

theorem amp_formula (k : Dir → ℝ) (q : Q) (i : Dir) :
    amp k q i = (if q.1.1 = i then 1 - planeW k (unit q.1.2) else 0) +
      (if q.1.2 = i then planeW k (unit q.1.1) - 1 else 0) := by
  unfold amp
  simp only [Fin.sum_univ_four, dirK, offK, Plaq.links, plq, sgnK]
  simp [planeW_zero]
  split_ifs <;> simp_all <;> ring

theorem planeW_unit (k : Dir → ℝ) (a : Dir) : planeW k (unit a) = Complex.exp (Complex.I * (k a : ℂ)) := by
  unfold planeW
  congr 2
  rw [Finset.sum_eq_single a]
  · simp [unit]
  · intro b _ hb
    simp [unit, hb]
  · simp

theorem sym_eq (k : Dir → ℝ) (i i' : Dir) :
    ∑ q : Q, ∑ kk : Fin 4, ∑ k' : Fin 4,
      (((if dirK q kk = i then sgnK kk else 0) * (if dirK q k' = i' then sgnK k' else 0) : ℝ) : ℂ) *
        planeW k (offK q k' - offK q kk) = symbolK0 k i i' := by
  simp only [sum_amp]
  rw [sum_Q]
  simp only [amp_formula, planeW_unit, q01, q02, q03, q12, q13, q23]
  fin_cases i <;> fin_cases i' <;>
  · simp [symbolK0, hsq, hvec, Matrix.vecMulVec, normSq_expI, conj_expI, Fin.sum_univ_four, map_sub]
    simp only [mul_sub, Complex.exp_neg]
    have h0 := Complex.exp_ne_zero (Complex.I * (k 0 : ℂ))
    have h1 := Complex.exp_ne_zero (Complex.I * (k 1 : ℂ))
    have h2 := Complex.exp_ne_zero (Complex.I * (k 2 : ℂ))
    have h3 := Complex.exp_ne_zero (Complex.I * (k 3 : ℂ))
    generalize Complex.exp (Complex.I * (k 0 : ℂ)) = u0 at *
    generalize Complex.exp (Complex.I * (k 1 : ℂ)) = u1 at *
    generalize Complex.exp (Complex.I * (k 2 : ℂ)) = u2 at *
    generalize Complex.exp (Complex.I * (k 3 : ℂ)) = u3 at *
    field_simp
    try ring

theorem symbol_wterms (n : ℕ) {c : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (hCj : ∀ j, CjW (n + 2) j ≤ Cj j) (k : Dir → ℝ) :
    (wterms (n + 2) c Cj hc hc2 hCj).symbol k = symbolK0 k := by
  ext i i'
  rw [symbol_closed n hc hc2 hCj, sym_eq]

theorem curlSq_nonneg (A : Link ℤ →₀ ℝ) : 0 ≤ curlSq A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem secondDeriv_wterms (n : ℕ) {c C : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hC : 1 ≤ C)
    (hCj : ∀ j, CjW (n + 2) j ≤ Cj j) :
    SecondDerivBounds (wterms (n + 2) c Cj hc hc2 hCj) C := by
  have hker : (wterms (n + 2) c Cj hc hc2 hCj).kernel = Kc := by
    funext e e'
    exact kernel_wterms n hc hc2 hCj e e'
  refine ⟨fun A => ?_, fun k => ?_⟩
  · rw [hker, quad_Kc]
    have h0 := curlSq_nonneg A
    constructor <;> nlinarith
  · rw [symbol_wterms n hc hc2 hCj, sub_self]
    have : mnorm (0 : Matrix Dir Dir ℂ) = 0 := by simp [mnorm]
    rw [this]
    positivity
end Symbol

/-! ## 9. Wilson's energy -/

section Assembly

variable {N : ℕ}

theorem rho_nonneg (hN : 0 < N) (V : SU N) : 0 ≤ rho V := by
  unfold rho
  have hU : (V : Matrix (Fin N) (Fin N) ℂ) ∈ unitary (Matrix (Fin N) (Fin N) ℂ) :=
    (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1
  have h1 : ((V : Matrix (Fin N) (Fin N) ℂ).trace).re ≤ N := by
    rw [Matrix.trace, Complex.re_sum]
    calc ∑ i, ((V : Matrix (Fin N) (Fin N) ℂ).diag i).re ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (Complex.re_le_norm _).trans (entry_norm_bound_of_unitary hU i i)
      _ = N := by simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have : ((V : Matrix (Fin N) (Fin N) ℂ).trace).re / N ≤ 1 := by
    rw [div_le_one hN']; exact h1
  linarith

theorem absSU_sq (hN : 0 < N) (V : SU N) : absSU V ^ 2 = 2 * rho V := by
  unfold absSU
  rw [Real.sq_sqrt (by linarith [rho_nonneg hN V])]

theorem rho_one (hN : 0 < N) : rho (1 : SU N) = 0 := by
  unfold rho
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show (((1 : SU N) : Matrix (Fin N) (Fin N) ℂ)) = 1 from rfl, Matrix.trace_one]
  simp [hN']

theorem wilsonAction_one (hN : 0 < N) {L : ℕ+} : wilsonAction (1 : Field (Torus L) (SU N)) = 0 := by
  unfold wilsonAction
  refine Finset.sum_eq_zero fun p _ => ?_
  have : hol (1 : Field (Torus L) (SU N)) p = 1 := by simp [hol]
  rw [this, rho_one hN]

theorem derivX_zero {R : Type} [CommRing R] [DecidableEq R] (X : Finset (Link R)) (U : Field R (SU N)) (i : ℕ) :
    derivX (fun _ : Field R (SU N) => (0 : ℝ)) X U i = 0 := by
  unfold derivX chart
  simp

theorem supDeriv_zero {R : Type} [CommRing R] [DecidableEq R] (X : Finset (Link R)) (i : ℕ) :
    supDeriv (fun _ : Field R (SU N) => (0 : ℝ)) X i = 0 := by
  unfold supDeriv
  refine le_antisymm (iSup_le fun U => ?_) bot_le
  have h0 : ‖derivX (fun _ : Field R (SU N) => (0 : ℝ)) X U i‖₊ = 0 := by
    rw [derivX_zero]
    exact @nnnorm_zero ((↥X → Lie N) [×i]→L[ℝ] ℝ) _
  rw [h0]
  simp

end Assembly

section Main

/-- The number `τ` of Wilson's energy. -/
def tauW (β : ℝ) : ℝ := (1 / 2) * β ^ (-(1 / 2 : ℝ)) * Real.exp (Real.log (Real.log β) ^ 2)

theorem tauW_bounds {β : ℝ} (hβ : 3 ≤ β) :
    tauW β * β ^ (1 / 2 : ℝ) * Real.exp (-(Real.log (Real.log β) ^ 2)) = 1 / 2 := by
  have hb : 0 < β := by linarith
  unfold tauW
  have h1 : β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hb]; simp
  have h2 : Real.exp (Real.log (Real.log β) ^ 2) * Real.exp (-(Real.log (Real.log β) ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc (1 / 2) * β ^ (-(1 / 2 : ℝ)) * Real.exp (Real.log (Real.log β) ^ 2) * β ^ (1 / 2 : ℝ) *
        Real.exp (-(Real.log (Real.log β) ^ 2))
      = (1 / 2) * (β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ)) *
        (Real.exp (Real.log (Real.log β) ^ 2) * Real.exp (-(Real.log (Real.log β) ^ 2))) := by ring
    _ = 1 / 2 := by rw [h1, h2]; ring

def admissible_wilson (n : ℕ) {c C : ℝ} {Cj : ℕ → ℝ} (hc : 0 < c) (hc2 : c ≤ 1 / 2) (hC : 1 ≤ C)
    (hCj : ∀ j, CjW (n + 2) j ≤ Cj j) (L : ℕ+) (β : ℝ) (hβ : 3 ≤ β) :
    AdmissibleData (n + 2) c C Cj L β (wilsonEnergy L β) := by
  have hN : 0 < n + 2 := by omega
  have hW : (wterms (n + 2) c Cj hc hc2 hCj).onTorus (L := L) = wilsonAction :=
    funext fun U => onTorus_wterms hc hc2 hCj U
  have hb : 0 ≤ β := by linarith
  exact
  { three_le := hβ
    continuous := by
      unfold wilsonEnergy
      exact (continuous_const.mul (continuous_wilsonAction (n + 2) L)).add continuous_const
    τ := tauW β
    tau_bounds := by
      rw [tauW_bounds hβ]
      exact ⟨hc2, by linarith⟩
    W := wterms (n + 2) c Cj hc hc2 hCj
    W_inv := by
      rw [hW]
      exact ⟨gaugeInv_wilsonAction (n + 2) L, symInv_wilsonAction (n + 2) L⟩
    W_second := secondDeriv_wterms n hc hc2 hC hCj
    E := fun _ _ => 0
    E_inv := ⟨fun g U => by simp, fun Θ U => by simp⟩
    E_gauge := fun X g U => rfl
    E_dep := fun X U U' _ => rfl
    E_smooth := fun X U => contDiffAt_const
    E_flat := fun X => rfl
    E_bound := by
      intro e j _
      have : ∀ X : Finset (Link (Torus L)),
          ENNReal.ofReal (Real.exp (c * sdiam X / Real.log β ^ 2) * tauW β ^ j) *
            supDeriv (fun _ : Field (Torus L) (SU (n + 2)) => (0 : ℝ)) X j = 0 := by
        intro X
        rw [supDeriv_zero, mul_zero]
      simp only [this]
      simp
    E_affine := by
      intro X _ e₀ _ A A' _ _
      rw [derivX_zero]
      rfl
    HS_const := by
      refine ⟨Real.log (∫ V : Field (Torus L) (SU (n + 2)), Real.exp (-(β * wilsonAction V)) ∂haarField L),
        fun U _ => ?_⟩
      simp only [hW, wilsonEnergy, Finset.sum_const_zero, add_zero]
      ring
    large_one := by
      intro U
      simp only [hW, wilsonEnergy, Finset.sum_const_zero, add_zero]
      have : 0 ≤ C * β ^ 2 * ((Finset.univ.filter fun p => tauW β < absSU (hol U p)).card : ℝ) := by
        have : 0 ≤ C := by linarith
        positivity
      linarith
    large_two := by
      intro U
      simp only [wilsonEnergy]
      rw [wilsonAction_one hN, mul_zero, add_sub_add_right_eq_sub, sub_zero]
      have h1 : c * β * ∑ p, min (absSU (hol U p) ^ 2) (tauW β * absSU (hol U p)) ≤ β * wilsonAction U := by
        unfold wilsonAction
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have h2 := absSU_sq hN (hol U p)
        have h3 := rho_nonneg hN (hol U p)
        have h4 : min (absSU (hol U p) ^ 2) (tauW β * absSU (hol U p)) ≤ 2 * rho (hol U p) :=
          (min_le_left _ _).trans h2.le
        have h5 : 0 ≤ c * β := by positivity
        calc c * β * min (absSU (hol U p) ^ 2) (tauW β * absSU (hol U p))
            ≤ c * β * (2 * rho (hol U p)) := mul_le_mul_of_nonneg_left h4 h5
          _ ≤ β * rho (hol U p) := by nlinarith [mul_nonneg hb h3]
      have h6 : 0 ≤ β ^ (-c) * ((Fintype.card (Pt (Torus L)) : ℕ) : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hb _) (Nat.cast_nonneg _)
      linarith }

theorem proof : ∀ n : ℕ, TW.Stmt n := fun n => by
  refine ⟨1 / 2, 1, CjW (n + 2), by norm_num, ?_⟩
  intro c C Cj hc hcW hC hCj L β hβ
  exact ⟨admissible_wilson n hc hcW hC hCj L β hβ, fun X => rfl, fun U => onTorus_wterms hc hcW hCj U⟩

end Main

end Bridge.TW
