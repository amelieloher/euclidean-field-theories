module

public import SigmaModel.Proofs.Compact.LocalCentres.Permutation
public import SigmaModel.Proofs.Compact.LocalCentres.Retraction

/-!
# Uniform reference-grid symmetries (P2:L1078–1082)

On a regular grid a fine coordinate decomposes uniquely into a coarse
coordinate and an offset. Block translations and reflections preserve the
bump weights, as does interchange of the axes.
-/

public section

open SigmaModel.Compact
open scoped Matrix

namespace SigmaModel.CompactLocalCentres

variable (g : Grid)

private theorem regular_side (hg : g.Legal) (hr : g.remainder = 0) :
    g.fine = g.L * g.coarse := by
  have h := hg.2.2.1
  unfold Grid.remainder at hr
  omega

@[expose] def blockAxis (x : ZMod g.fine) : ZMod g.coarse :=
  (x.val / g.L : ℕ)

@[expose] def axisOffset (x : ZMod g.fine) : ℕ := x.val % g.L

@[expose] def fineAxis (Y : ZMod g.coarse) (k : ℕ) : ZMod g.fine :=
  (g.L * Y.val + k : ℕ)

theorem blockAxis_val (hg : g.Legal) (hr : g.remainder = 0)
    (x : ZMod g.fine) : (blockAxis g x).val = x.val / g.L := by
  unfold blockAxis
  apply ZMod.val_natCast_of_lt
  rw [Nat.div_lt_iff_lt_mul (by have := hg.2.1; omega), mul_comm]
  rw [← regular_side g hg hr]
  exact ZMod.val_lt x

private theorem axisOffset_lt (hg : g.Legal) (x : ZMod g.fine) :
    axisOffset g x < g.L := Nat.mod_lt _ (by have := hg.2.1; omega)

private theorem fineAxis_val (hg : g.Legal) (hr : g.remainder = 0)
    (Y : ZMod g.coarse) {k : ℕ} (hk : k < g.L) :
    (fineAxis g Y k).val = g.L * Y.val + k := by
  unfold fineAxis
  apply ZMod.val_natCast_of_lt
  rw [regular_side g hg hr]
  have h := ZMod.val_lt Y
  have h' := Nat.mul_le_mul_left g.L (show Y.val + 1 ≤ g.coarse by omega)
  rw [Nat.mul_add, Nat.mul_one] at h'
  omega

private theorem fineAxis_block (hg : g.Legal) (hr : g.remainder = 0)
    (Y : ZMod g.coarse) (k : ℕ) (hk : k < g.L) :
    blockAxis g (fineAxis g Y k) = Y := by
  unfold blockAxis
  rw [fineAxis_val g hg hr Y hk, Nat.mul_add_div (by have := hg.2.1; omega),
    Nat.div_eq_of_lt hk, add_zero, ZMod.natCast_zmod_val]

private theorem fineAxis_offset (hg : g.Legal) (hr : g.remainder = 0)
    (Y : ZMod g.coarse) (k : ℕ) (hk : k < g.L) :
    axisOffset g (fineAxis g Y k) = k := by
  unfold axisOffset
  rw [fineAxis_val g hg hr Y hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

private theorem fineAxis_reconstruct (hg : g.Legal) (hr : g.remainder = 0)
    (x : ZMod g.fine) : fineAxis g (blockAxis g x) (axisOffset g x) = x := by
  unfold fineAxis axisOffset
  rw [blockAxis_val g hg hr, add_comm, Nat.mod_add_div, ZMod.natCast_zmod_val]

private theorem fineAxis_translate (hg : g.Legal) (hr : g.remainder = 0)
    (Y a : ZMod g.coarse) (k : ℕ) :
    fineAxis g (Y + a) k = fineAxis g Y k + (g.L * a.val : ℕ) := by
  unfold fineAxis
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, regular_side g hg hr]
  have h : (Y + a).val ≡ Y.val + a.val [MOD g.coarse] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h' := (h.mul_left' g.L).add (Nat.ModEq.refl k)
  simpa [Nat.mul_add, add_right_comm] using h'

private theorem fineAxis_reflect (hg : g.Legal) (hr : g.remainder = 0)
    (Y : ZMod g.coarse) (k : ℕ) (hk : k < g.L) :
    fineAxis g (-Y) (g.L - 1 - k) = (g.L : ZMod g.fine) - 1 - fineAxis g Y k := by
  have he : (g.L * (-Y).val + g.L * Y.val : ℕ) ≡ 0 [MOD g.L * g.coarse] := by
    have h : (-Y).val + Y.val ≡ 0 [MOD g.coarse] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, Nat.cast_zero, neg_add_cancel]
    simpa [Nat.mul_add] using h.mul_left' g.L
  rw [← regular_side g hg hr, ← ZMod.natCast_eq_natCast_iff] at he
  push_cast at he
  unfold fineAxis
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  linear_combination he

theorem index_regular (hr : g.remainder = 0) (x : g.X) :
    g.index x = (blockAxis g x.1, blockAxis g x.2) := by
  simp [Grid.index, axisIndex, hr, blockAxis]

private theorem coord_regular (hg : g.Legal) (hr : g.remainder = 0)
    (x : ZMod g.fine) :
    g.coord (blockAxis g x).val x.val =
      ((axisOffset g x : ℝ) - ((g.L : ℝ) - 1) / 2) / g.L := by
  have he : x.val = g.L * (blockAxis g x).val + axisOffset g x := by
    rw [blockAxis_val g hg hr, axisOffset, add_comm, Nat.mod_add_div]
  unfold Grid.coord axisStart Grid.width
  simp only [hr, Nat.min_zero, add_zero, Nat.not_lt_zero, ite_false]
  congr 1
  push_cast
  have he' : (x.val : ℝ) = g.L * (blockAxis g x).val + axisOffset g x := by exact_mod_cast he
  linarith

theorem block_translate (hg : g.Legal) (hr : g.remainder = 0)
    (x : ZMod g.fine) (a : ZMod g.coarse) :
    blockAxis g (x + (g.L * a.val : ℕ)) = blockAxis g x + a ∧
    axisOffset g (x + (g.L * a.val : ℕ)) = axisOffset g x := by
  have he := fineAxis_translate g hg hr (blockAxis g x) a (axisOffset g x)
  rw [fineAxis_reconstruct g hg hr] at he
  rw [← he, fineAxis_block g hg hr _ _ (axisOffset_lt g hg x),
    fineAxis_offset g hg hr _ _ (axisOffset_lt g hg x)]
  exact ⟨rfl, rfl⟩

theorem block_reflect (hg : g.Legal) (hr : g.remainder = 0)
    (x : ZMod g.fine) :
    blockAxis g ((g.L : ZMod g.fine) - 1 - x) = -blockAxis g x ∧
    axisOffset g ((g.L : ZMod g.fine) - 1 - x) = g.L - 1 - axisOffset g x := by
  have hk := axisOffset_lt g hg x
  have he := fineAxis_reflect g hg hr (blockAxis g x) (axisOffset g x) hk
  rw [fineAxis_reconstruct g hg hr] at he
  rw [← he, fineAxis_block g hg hr _ _ (by omega), fineAxis_offset g hg hr _ _ (by omega)]
  exact ⟨rfl, rfl⟩

/-- Block translations on the fine torus. -/
@[expose] def fineTranslate (a : g.Y) : g.X ≃ g.X :=
  Equiv.addRight ((g.L * a.1.val : ℕ), (g.L * a.2.val : ℕ))

@[expose] def fineReflect : g.X ≃ g.X :=
  Equiv.prodCongr (Equiv.subLeft ((g.L : ZMod g.fine) - 1)) (Equiv.refl _)

@[expose] def coarseReflect : g.Y ≃ g.Y :=
  Equiv.prodCongr (Equiv.neg _) (Equiv.refl _)

theorem regular_Q_of_raw (φ : ℝ → ℝ) (e : g.X ≃ g.X) (f : g.Y ≃ g.Y)
    (hraw : ∀ Y x, g.raw φ (f Y) (e x) = g.raw φ Y x) :
    (g.Q φ).submatrix f e = g.Q φ := by
  ext Y x
  change g.raw φ (f Y) (e x) / (∑ z, g.raw φ (f Y) z) = _
  have he := Fintype.sum_equiv e (fun z => g.raw φ Y z) (fun z => g.raw φ (f Y) z)
    (fun z => (hraw Y z).symm)
  rw [hraw, ← he]
  rfl

theorem regular_Q_translate (φ : ℝ → ℝ) (hg : g.Legal) (hr : g.remainder = 0)
    (a : g.Y) : (g.Q φ).submatrix (Equiv.addRight a) (fineTranslate g a) = g.Q φ := by
  apply regular_Q_of_raw
  intro Y x
  have h₁ := block_translate g hg hr x.1 a.1
  have h₂ := block_translate g hg hr x.2 a.2
  have hi : g.index (fineTranslate g a x) = g.index x + a := by
    rw [index_regular g hr, index_regular g hr]
    exact Prod.ext h₁.1 h₂.1
  have hc₁ : g.coord (g.index (fineTranslate g a x)).1.val (fineTranslate g a x).1.val =
      g.coord (g.index x).1.val x.1.val := by
    rw [index_regular g hr, index_regular g hr]
    simp only [coord_regular g hg hr]
    rw [show axisOffset g (fineTranslate g a x).1 = axisOffset g x.1 from h₁.2]
  have hc₂ : g.coord (g.index (fineTranslate g a x)).2.val (fineTranslate g a x).2.val =
      g.coord (g.index x).2.val x.2.val := by
    rw [index_regular g hr, index_regular g hr]
    simp only [coord_regular g hg hr]
    rw [show axisOffset g (fineTranslate g a x).2 = axisOffset g x.2 from h₂.2]
  unfold Grid.raw
  change (if g.index (fineTranslate g a x) = Y + a then _ else _) = _
  by_cases h : g.index x = Y
  · rw [← h]
    have he : g.index (fineTranslate g a x) = (Equiv.addRight a) (g.index x) := hi
    rw [ite_eq_left hi, ite_eq_left rfl]
    rw [← he, hc₁, hc₂]
  · simp [hi, h]

theorem regular_Q_swap (φ : ℝ → ℝ) :
    (g.Q φ).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) = g.Q φ := by
  apply regular_Q_of_raw
  intro Y x
  unfold Grid.raw
  by_cases h : g.index x = Y
  · have he : g.index (Equiv.prodComm _ _ x) = Equiv.prodComm _ _ Y :=
      congrArg (Equiv.prodComm _ _) h
    rw [ite_eq_left he, ite_eq_left h]
    exact mul_comm _ _
  · have he : g.index (Equiv.prodComm _ _ x) ≠ Equiv.prodComm _ _ Y := by
      intro h'
      exact h ((Equiv.prodComm _ _).injective h')
    rw [ite_eq_right he, ite_eq_right h]

theorem regular_Q_reflect (φ : ℝ → ℝ) (hφ : IsBump φ)
    (hg : g.Legal) (hr : g.remainder = 0) :
    (g.Q φ).submatrix (coarseReflect g) (fineReflect g) = g.Q φ := by
  apply regular_Q_of_raw
  intro Y x
  have h₁ := block_reflect g hg hr x.1
  have hi : g.index (fineReflect g x) = coarseReflect g (g.index x) := by
    rw [index_regular g hr, index_regular g hr]
    exact Prod.ext h₁.1 rfl
  have hc₁ : g.coord (g.index (fineReflect g x)).1.val (fineReflect g x).1.val =
      -g.coord (g.index x).1.val x.1.val := by
    rw [index_regular g hr, index_regular g hr]
    simp only [coord_regular g hg hr]
    rw [show axisOffset g (fineReflect g x).1 = g.L - 1 - axisOffset g x.1 from h₁.2]
    have hk := axisOffset_lt g hg x.1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  have hc₂ : g.coord (g.index (fineReflect g x)).2.val (fineReflect g x).2.val =
      g.coord (g.index x).2.val x.2.val := by
    rw [index_regular g hr, index_regular g hr]
    rfl
  unfold Grid.raw
  by_cases h : g.index x = Y
  · rw [← h, ite_eq_left hi, ite_eq_left rfl, ← hi, hc₁, hc₂, hφ.even]
  · have he : g.index (fineReflect g x) ≠ coarseReflect g Y := by
      rw [hi]
      exact fun h' => h ((coarseReflect g).injective h')
    rw [ite_eq_right he, ite_eq_right h]

private theorem dist_translate {R : ℕ} (a x y : Site R R) :
    siteDist (x + a) (y + a) = siteDist x y := by
  unfold siteDist
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

private theorem dist_reflect {R : ℕ} (a : ZMod R) (x y : Site R R) :
    siteDist (a - x.1, x.2) (a - y.1, y.2) = siteDist x y := by
  unfold siteDist
  simp only [sub_sub_sub_cancel_left, ← neg_sub x.1 y.1, ZMod.natAbs_valMinAbs_neg]

private theorem dist_swap {R : ℕ} (x y : Site R R) :
    siteDist (x.2, x.1) (y.2, y.1) = siteDist x y := by
  unfold siteDist
  exact Nat.add_comm _ _

private theorem chart_permute {R n : ℕ} [NeZero R]
    (e : Site R R ≃ Site R R)
    (he : ∀ x y, siteDist (e x) (e y) = siteDist x y)
    {τ : ℝ} (q : Config (Site R R) n) (hq : q ∈ chart τ) :
    q ∘ e ∈ chart τ :=
  chart_pullback_of_adjacent e
    (fun y μ => by rw [he]; exact Bg.PathGeometry.dist_step_le (y, μ)) q hq

theorem referenceMinimum_symmetry {n : ℕ} (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (hg : g.Legal) (hr : g.remainder = 0)
    (I : Incoming g n) {τ b C rate : ℝ} (hτ : 0 < τ)
    (hreg : IsRegularEnergy τ C rate I.U) (hscalar : IsScalarHessian I.U I.K)
    (hSym : ReferenceSymmetry τ I.U)
    (hleft : g.C φ I.K * g.A φ I.K = 1) (hright : g.A φ I.K * g.C φ I.K = 1)
    (hdom : g.CoordinateDomain (n := n) φ I.K τ)
    (Sstar : Config g.Y n → Config g.X n) (hmin : g.MinimumFamily φ b τ I Sstar)
    (huniq : ∀ V ∈ chart (8 * τ), ∀ S,
      g.IsMinimum φ b τ I.K I.U V S → S = Sstar V) :
    g.ReferenceCentres τ Sstar := by
  have hperm (e : g.X ≃ g.X) (f : g.Y ≃ g.Y)
      (hQ : (g.Q φ).submatrix f e = g.Q φ)
      (hInv : ∀ q ∈ chart τ, I.U (q ∘ e) = I.U q)
      (hf : ∀ x y, siteDist (f x) (f y) = siteDist x y)
      (V : Config g.Y n) (hV : V ∈ chart (4 * τ)) :
      Sstar (V ∘ f) = Sstar V ∘ e := by
    have hV8 : V ∈ chart (8 * τ) := fun b => (hV b).trans (by linarith)
    have hK := scalarHessian_permute hn hτ I.U I.K hreg hscalar e hInv
    have hP := prediction_permute g φ I.K e f hK hQ hleft hright
    exact minimumFamily_permute g φ I hτ e f hP hQ hInv hdom Sstar hmin huniq V hV8
      (chart_permute f hf V hV8)
  refine ⟨?_, ?_, ?_⟩
  · intro a V hV x
    simpa [fineTranslate, Function.comp_def, Nat.cast_mul] using
      congrFun (hperm (fineTranslate g a) (Equiv.addRight a)
        (regular_Q_translate g φ hg hr a) (fun q hq => hSym.1 _ q hq)
        (dist_translate a) V hV) x
  · intro V hV x
    have hInv (q : Config g.X n) (hq : q ∈ chart τ) :
        I.U (q ∘ fineReflect g) = I.U q := by
      let a : g.X := ((g.L : ZMod g.fine) - 1, 0)
      let q' : Config g.X n := q ∘ Equiv.addRight a
      have hq' := chart_permute (Equiv.addRight a) (dist_translate a) q hq
      calc
        _ = I.U (fun x => q' (-x.1, x.2)) := by
          congr 1
          funext x
          change q (fineReflect g x) = q ((-x.1, x.2) + a)
          apply congrArg q
          apply Prod.ext
          · change (g.L : ZMod g.fine) - 1 - x.1 = -x.1 + ((g.L : ZMod g.fine) - 1)
            abel
          · simp [a, fineReflect]
        _ = I.U q' := hSym.2.1 q' hq'
        _ = I.U q := hSym.1 a q hq
    exact congrFun (hperm (fineReflect g) (coarseReflect g)
      (regular_Q_reflect g φ hφ hg hr) hInv
      (by intro x y
          change siteDist (-x.1, x.2) (-y.1, y.2) = siteDist x y
          simpa only [zero_sub] using dist_reflect (0 : ZMod g.coarse) x y) V hV) x
  · intro V hV x
    exact congrFun (hperm (Equiv.prodComm _ _) (Equiv.prodComm _ _)
      (regular_Q_swap g φ) (fun q hq => hSym.2.2 q hq) dist_swap V hV) x

end SigmaModel.CompactLocalCentres

