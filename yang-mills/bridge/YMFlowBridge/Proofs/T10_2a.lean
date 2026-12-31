import YMFlowBridge.Statements.Admissible
import YM.RG.ActivityBounds

/-! # Proof of T10.2(a) -/

namespace Bridge.T10_2a

open YM YM.Lattice YM.RG YM.Wilson YMFlow
open scoped BigOperators

private theorem finite_prod_summable {I J : Type} [Fintype I] {f : I × J → ℝ}
    (h : ∀ i, Summable (fun j => ‖f (i, j)‖)) :
    Summable (fun z => ‖f z‖) :=
  (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨h, Summable.of_finite⟩

private theorem atom_summable {Gg : Gauge} {s : Side} {k : ℕ} (a : ℕ → Atom Gg k)
    {σ C : ℝ} (hσ : 0 < σ) (h : SumBudget (fun i => (a i).budget σ) C)
    (U : Config Gg s) (x : Lattice.Site s) :
    Summable (fun i => ‖(a i).unmasked U x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
    rw [Real.norm_eq_abs]
    exact ((a i).unmasked_bound U x).trans
      (mul_le_mul_of_nonneg_right ((a i).lower_budget σ hσ) (by positivity)))
    (h.2.1.mul_right _)

private def kindEquiv :
    PlaqAxes ⊕ ((PlaqAxes × (ℕ × ℕ)) ⊕ (ℕ ⊕ (ℕ ⊕ ℕ))) ≃ WKind where
  toFun
    | .inl q => .plaq q
    | .inr (.inl (q, i, j)) => .row q i j
    | .inr (.inr (.inl k)) => .cubic k
    | .inr (.inr (.inr (.inl k))) => .quartic k
    | .inr (.inr (.inr (.inr k))) => .loop k
  invFun
    | .plaq q => .inl q
    | .row q i j => .inr (.inl (q, i, j))
    | .cubic k => .inr (.inr (.inl k))
    | .quartic k => .inr (.inr (.inr (.inl k)))
    | .loop k => .inr (.inr (.inr (.inr k)))
  left_inv := by
    rintro (q | (⟨q, i, j⟩ | (k | (k | k)))) <;> rfl
  right_inv := by intro k; cases k <;> rfl

private theorem kind_summable (f : WKind → ℝ)
    (hp : Summable fun q => f (.plaq q))
    (hr : Summable fun z : PlaqAxes × (ℕ × ℕ) => f (.row z.1 z.2.1 z.2.2))
    (hc : Summable fun k => f (.cubic k)) (hq : Summable fun k => f (.quartic k))
    (hl : Summable fun k => f (.loop k)) : Summable f := by
  let g := Sum.elim (fun q => f (.plaq q))
    (Sum.elim (fun z : PlaqAxes × (ℕ × ℕ) => f (.row z.1 z.2.1 z.2.2))
      (Sum.elim (fun k => f (.cubic k))
        (Sum.elim (fun k => f (.quartic k)) (fun k => f (.loop k)))))
  have hg : f ∘ kindEquiv = g := by
    funext z
    rcases z with (q | (⟨q, i, j⟩ | (k | (k | k)))) <;> rfl
  apply kindEquiv.summable_iff.mp
  rw [hg]
  exact Summable.sum _ hp (Summable.sum _ hr (Summable.sum _ hc (Summable.sum _ hq hl)))

private theorem inner_summable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : ℕ → E) (h : Summable fun i => ‖a i‖) :
    Summable fun ij : ℕ × ℕ => ‖inner ℝ (a ij.1) (a ij.2)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_inner_le_norm _ _)
    (h.mul_of_nonneg h (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))

private theorem signed_summable {Gg : Gauge} {s : Side} {R : PathData Gg} {c : Clip}
    {σ C Λ β : ℝ} (h : R.Bounds c σ C Λ) (U : Config Gg s) (x : Lattice.Site s)
    (t : Signed) : Summable (fun k => ‖wTerm R c β (t, k) (expandAt x U)‖) := by
  classical
  let V := expandAt x U
  let f (t : Signed) (k : WKind) := wTerm R c β (t, k) V
  let y := (t.actEquiv (R := Per s)).symm x
  let U' := pull t 0 U
  have hv : expandAt y U' = pull t 0 V := by
    rw [expandAt_pull]
    simp only [affine, add_zero, V]
    exact congrArg (fun z => pull t 0 (expandAt z U))
      ((t.actEquiv (R := Per s)).apply_symm_apply x)
  let a (q : PlaqAxes) (i : ℕ) := R.ellTerms (y, q) i U'
  have ha (q : PlaqAxes) : Summable fun i => ‖a q i‖ := (R.ell_dominated h (y, q)).absolute U'
  have hr (q : PlaqAxes) := inner_summable (a q) (ha q)
  let d := (Fintype.card Signed : ℝ)⁻¹
  have he (q : PlaqAxes) (i j : ℕ) :
      f t (.row q i j) = (d / 2) * inner ℝ (a q i) (a q j) := by
    simp only [f, V, wTerm, d, a, PathData.ellTerms, Slot.atSite, hv,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hrow (q : PlaqAxes) : Summable fun ij : ℕ × ℕ => ‖f t (.row q ij.1 ij.2)‖ := by
    simpa only [he, norm_mul] using (hr q).mul_left ‖d / 2‖
  have hrows := finite_prod_summable (f := fun z : PlaqAxes × (ℕ × ℕ) =>
    f t (.row z.1 z.2.1 z.2.2)) hrow
  have h3 := atom_summable R.cubic h.width h.three U' y
  have h4 := atom_summable R.quartic h.width h.four U' y
  have h2 := atom_summable R.loop h.width h.two U' y
  simp only [Atom.unmasked, Slot.atSite, hv] at h3 h4 h2
  have hc : Summable (fun k => ‖f t (.cubic k)‖) := by
    simpa only [f, wTerm, norm_mul] using h3.mul_left ‖d‖
  have hq : Summable (fun k => ‖f t (.quartic k)‖) := by
    simpa only [f, wTerm, norm_mul] using h4.mul_left ‖d‖
  have hl : Summable (fun k => ‖f t (.loop k)‖) := by
    simpa only [f, wTerm, norm_mul] using h2.mul_left ‖d * β⁻¹‖
  have hp : Summable (fun q : PlaqAxes => ‖f t (.plaq q)‖) := Summable.of_finite
  change Summable (fun k => ‖f t k‖)
  exact kind_summable (fun k => ‖f t k‖) hp hrows hc hq hl

private theorem term_summable {Gg : Gauge} {s : Side} {R : PathData Gg} {c : Clip}
    {σ C Λ β : ℝ} (h : R.Bounds c σ C Λ) (U : Config Gg s) (x : Lattice.Site s) :
    Summable (fun t => wTerm R c β t (expandAt x U)) :=
  (finite_prod_summable (f := fun z => wTerm R c β z (expandAt x U))
    (signed_summable (β := β) h U x)).of_norm

private theorem read_pull {n : ℕ} {L : ℕ+} (Θ : YMFlow.Sym (Torus L))
    (U : Field (Torus L) (SU (n + 2))) :
    read (Θ.pull U) =
      pull (⟨Θ.perm, Θ.flip ∘ Θ.perm⟩ : Signed) Θ.shift (read U) := by
  let s : Signed := ⟨Θ.perm, Θ.flip ∘ Θ.perm⟩
  have hbase (x : Lattice.Site L) : affine s Θ.shift x = Θ.apply x := by
    funext j
    simp [affine, s, Signed.act, YMFlow.Sym.apply, YMFlow.Sym.sgn]
  funext l
  have hi : ((posDir l.2).rotate s).dir = Θ.perm l.2 := rfl
  have hn : ((posDir l.2).rotate s).neg = Θ.flip (Θ.perm l.2) := by
    simp [Step.rotate, posDir, s]
  change toEl (Θ.pull U l) = _
  rw [pull, Step.read, Step.used, hbase, hn, hi]
  unfold YMFlow.Sym.pull YMFlow.Sym.applyLink
  cases h : Θ.flip (Θ.perm l.2) <;> simp [h, read, toEl_inv, show (unit (Θ.perm l.2) : Pt (Torus L)) = step (Θ.perm l.2) from rfl]

private theorem read_periodic {n : ℕ} {L : Side} (U : Field (Torus L) (SU (n + 2)))
    (x : Lattice.Site L) :
    read (YMFlow.translate (liftPt x) (periodic L U)) = expandAt x (read U) := by
  have hx : wrap L (liftPt x) = x := by
    funext j
    change ((↑((x j).val : ℤ)) : ZMod L.val) = x j
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  funext e
  change toEl (U (wrap L (e.1 + liftPt x), e.2)) = toEl (U (wrap L e.1 + x, e.2))
  rw [map_add, hx]

private theorem gauge_periodic {n : ℕ} {L : Side} (g : YMFlow.Gauge (Torus L) (n + 2))
    (U : Field (Torus L) (SU (n + 2))) (x : Lattice.Site L) :
    YMFlow.translate (liftPt x) (periodic L (gaugeAct g U)) =
      gaugeAct (fun y => g (wrap L (y + liftPt x)))
        (YMFlow.translate (liftPt x) (periodic L U)) := by
  funext e
  simp only [YMFlow.translate, periodic, gaugeAct, projLink]
  change g (wrap L (e.1 + liftPt x)) * U (wrap L (e.1 + liftPt x), e.2) *
      (g (wrap L (e.1 + liftPt x) + step e.2))⁻¹ = _
  congr 3
  change wrap L (e.1 + liftPt x) + step e.2 = wrap L (e.1 + step e.2 + liftPt x)
  rw [add_right_comm, map_add (wrap L) (e.1 + liftPt x), wrap_step]

private theorem torus_pull {Gg : Gauge} {L : Side} (R : PathData Gg) (c : Clip)
    (β : ℝ) (s : Signed) (b : Lattice.Site L) (U : Config Gg L) :
    Wtorus R c β (pull s b U) = Wtorus R c β U := by
  classical
  let e : Lattice.Site L ≃ Lattice.Site L := s.actEquiv.toEquiv.trans (Equiv.addRight b)
  let k : Signed × WKind ≃ Signed × WKind :=
    (Equiv.mulLeft s).prodCongr (Equiv.refl _)
  unfold Wtorus
  refine Fintype.sum_equiv e _ _ fun x => ?_
  unfold wSite
  refine Eq.trans ?_ (k.tsum_eq (fun z => wTerm R c β z (expandAt (e x) U)))
  apply tsum_congr
  rintro ⟨t, j⟩
  have he : affine s b x = e x := rfl
  have hk : k (t, j) = (s * t, j) := rfl
  rw [hk, expandAt_pull, he]
  cases j <;> simp only [wTerm, pull_pull, affine, Signed.act_zero, zero_add]

theorem proof : ∀ n, T10_2a.Stmt n := by
  intro n p _ b
  refine ⟨0, ?_⟩
  intro c Cj F _ nn v i u w hu W hW
  have heq (U : Field (Torus ((F.levels nn).S.side i v)) (SU (n + 2))) :
      W.onTorus U = Wtorus u.path u.clip u.beta (read U) := by
    unfold LocalTerms.onTorus Wtorus
    apply Finset.sum_congr rfl
    intro x _
    simp only [hW, aCore, read_periodic]
    exact ((term_summable (β := u.beta) hu.lives.valid.paths (read U) x).hasSum.tsum_fiberwise
      (wSupport u.path)).tsum_eq
  refine ⟨heq, ?_, ?_⟩
  · intro g U
    unfold LocalTerms.onTorus
    apply Finset.sum_congr rfl
    intro x _
    rw [gauge_periodic]
    exact tsum_congr fun X => W.gauge X _ _
  · intro Θ U
    rw [heq, heq, read_pull]
    exact torus_pull _ _ _ _ _ _

end Bridge.T10_2a
