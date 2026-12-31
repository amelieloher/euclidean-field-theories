import Comparator.M4.SolutionBasic
import YMFlow.M456.Proofs.All

/-! # Comparator `M4`: transport between the Challenge's structures and the project's (hand-written) -/

noncomputable section

namespace YMFlowChallenge.Transport

-- The elaborator must unfold structurally recursive definitions (`flowLaw`) at a variable argument to see that the
-- Challenge's copy and the project's are the same; smart unfolding stops it there. This changes no limit.
set_option smartUnfolding false

/-! Maps between the structures of the Challenge's vocabulary (namespace `YMFlowChallenge`) and the project's
(namespace `YMFlow`). The two declarations of each structure are the same text in two namespaces, so every map is
fieldwise: a data field is copied, and a Prop field is the same proof, read at the other type (definitionally equal
after unfolding), except where its statement quantifies over another structure, where that structure's map is
applied. Suffix `toP`: Challenge to project; `ofP`: project to Challenge. -/

section Sym

variable {R : Type}

/-- A symmetry of the Challenge as one of the project. -/
def Sym.toP (Θ : YMFlowChallenge.Sym R) : YMFlow.Sym R := ⟨Θ.perm, Θ.flip, Θ.shift⟩

/-- A symmetry of the project as one of the Challenge. -/
def Sym.ofP (Θ : YMFlow.Sym R) : YMFlowChallenge.Sym R := ⟨Θ.perm, Θ.flip, Θ.shift⟩

end Sym

section LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- Local terms of the project as local terms of the Challenge. -/
def LocalTerms.ofP (W : YMFlow.LocalTerms N c Cj) : YMFlowChallenge.LocalTerms N c Cj where
  c_pos := W.c_pos
  a := W.a
  dep := W.dep
  smooth := W.smooth
  gauge := W.gauge
  summable := W.summable

/-- Local terms of the Challenge as local terms of the project. -/
def LocalTerms.toP (W : YMFlowChallenge.LocalTerms N c Cj) : YMFlow.LocalTerms N c Cj where
  c_pos := W.c_pos
  a := W.a
  dep := W.dep
  smooth := W.smooth
  gauge := W.gauge
  summable := W.summable

end LocalTerms

section AdmissibleData

variable {N : ℕ} {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ}
  {H : YMFlow.Field (YMFlow.Torus L) (YMFlow.SU N) → ℝ}

/-- Admissible data of the project as admissible data of the Challenge. -/
def AdmissibleData.ofP (d : YMFlow.AdmissibleData N c C Cj L α H) :
    YMFlowChallenge.AdmissibleData N c C Cj L α H where
  three_le := d.three_le
  continuous := d.continuous
  τ := d.τ
  tau_bounds := d.tau_bounds
  W := LocalTerms.ofP d.W
  W_inv := ⟨d.W_inv.1, fun Θ U => d.W_inv.2 (Sym.toP Θ) U⟩
  W_second := d.W_second
  E := d.E
  E_inv := ⟨d.E_inv.1, fun Θ U => d.E_inv.2 (Sym.toP Θ) U⟩
  E_gauge := d.E_gauge
  E_dep := d.E_dep
  E_smooth := d.E_smooth
  E_flat := d.E_flat
  E_bound := d.E_bound
  E_affine := d.E_affine
  HS_const := d.HS_const
  large_one := d.large_one
  large_two := d.large_two

/-- Admissible data of the Challenge as admissible data of the project. -/
def AdmissibleData.toP (d : YMFlowChallenge.AdmissibleData N c C Cj L α H) :
    YMFlow.AdmissibleData N c C Cj L α H where
  three_le := d.three_le
  continuous := d.continuous
  τ := d.τ
  tau_bounds := d.tau_bounds
  W := LocalTerms.toP d.W
  W_inv := ⟨d.W_inv.1, fun Θ U => d.W_inv.2 (Sym.ofP Θ) U⟩
  W_second := d.W_second
  E := d.E
  E_inv := ⟨d.E_inv.1, fun Θ U => d.E_inv.2 (Sym.ofP Θ) U⟩
  E_gauge := d.E_gauge
  E_dep := d.E_dep
  E_smooth := d.E_smooth
  E_flat := d.E_flat
  E_bound := d.E_bound
  E_affine := d.E_affine
  HS_const := d.HS_const
  large_one := d.large_one
  large_two := d.large_two

end AdmissibleData

section Construction

variable {N : ℕ} {ε : ℝ}

/-- A construction of the project as one of the Challenge. -/
def Construction.ofP (K : YMFlow.Construction N ε) : YMFlowChallenge.Construction N ε where
  two_le_N := K.two_le_N
  ε_pos := K.ε_pos
  ε_le := K.ε_le
  b := K.b
  b_odd := K.b_odd
  three_le_b := K.three_le_b
  R₀ := K.R₀
  r := K.r
  four_le_r := K.four_le_r
  Q := K.Q
  Q_meas := K.Q_meas
  Q_local := K.Q_local
  Q_gauge := K.Q_gauge
  Q_sym := fun h Θ U => K.Q_sym h (Sym.toP Θ) U
  δ₀ := K.δ₀
  δ₀_pos := K.δ₀_pos
  q := K.q
  q_local := K.q_local
  Q_flat := K.Q_flat
  q_smooth := K.q_smooth
  Cq := K.Cq
  q_bound := K.q_bound
  Q_one := K.Q_one
  ψ := K.ψ
  q_deriv := K.q_deriv
  Tbar_grad := K.Tbar_grad
  βstar := K.βstar
  three_le_βstar := K.three_le_βstar
  L₀ := K.L₀
  L₀_pos := K.L₀_pos
  four_dvd_L₀ := K.four_dvd_L₀
  c := K.c
  C := K.C
  Cj := K.Cj
  c_pos := K.c_pos
  C_pos := K.C_pos
  Cj_pos := K.Cj_pos
  wilson := fun L β hβ => by
    obtain ⟨d, hE, hW⟩ := K.wilson L β hβ
    exact ⟨AdmissibleData.ofP d, hE, hW⟩
  step := fun n hn L' hL' β hlo hhi => by
    obtain ⟨βs, h0, hs⟩ := K.step n hn L' hL' β hlo hhi
    refine ⟨βs, h0, fun m hm => ?_⟩
    obtain ⟨⟨H, hH, ⟨d⟩⟩, hr⟩ := hs m hm
    exact ⟨⟨H, hH, ⟨AdmissibleData.ofP d⟩⟩, hr⟩

/-- A construction of the Challenge as one of the project. -/
def Construction.toP (K : YMFlowChallenge.Construction N ε) : YMFlow.Construction N ε where
  two_le_N := K.two_le_N
  ε_pos := K.ε_pos
  ε_le := K.ε_le
  b := K.b
  b_odd := K.b_odd
  three_le_b := K.three_le_b
  R₀ := K.R₀
  r := K.r
  four_le_r := K.four_le_r
  Q := K.Q
  Q_meas := K.Q_meas
  Q_local := K.Q_local
  Q_gauge := K.Q_gauge
  Q_sym := fun h Θ U => K.Q_sym h (Sym.ofP Θ) U
  δ₀ := K.δ₀
  δ₀_pos := K.δ₀_pos
  q := K.q
  q_local := K.q_local
  Q_flat := K.Q_flat
  q_smooth := K.q_smooth
  Cq := K.Cq
  q_bound := K.q_bound
  Q_one := K.Q_one
  ψ := K.ψ
  q_deriv := K.q_deriv
  Tbar_grad := K.Tbar_grad
  βstar := K.βstar
  three_le_βstar := K.three_le_βstar
  L₀ := K.L₀
  L₀_pos := K.L₀_pos
  four_dvd_L₀ := K.four_dvd_L₀
  c := K.c
  C := K.C
  Cj := K.Cj
  c_pos := K.c_pos
  C_pos := K.C_pos
  Cj_pos := K.Cj_pos
  wilson := fun L β hβ => by
    obtain ⟨d, hE, hW⟩ := K.wilson L β hβ
    exact ⟨AdmissibleData.toP d, hE, hW⟩
  step := fun n hn L' hL' β hlo hhi => by
    obtain ⟨βs, h0, hs⟩ := K.step n hn L' hL' β hlo hhi
    refine ⟨βs, h0, fun m hm => ?_⟩
    obtain ⟨⟨H, hH, ⟨d⟩⟩, hr⟩ := hs m hm
    exact ⟨⟨H, hH, ⟨AdmissibleData.toP d⟩⟩, hr⟩

end Construction

end YMFlowChallenge.Transport

end

noncomputable section

namespace YMFlowChallenge.Transport

set_option smartUnfolding false

section LocalAction

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- A local action of the Challenge as one of the project. -/
def LocalAction.toP (W : YMFlowChallenge.LocalAction N c Cj) : YMFlow.LocalAction N c Cj where
  toLocalTerms := LocalTerms.toP W.toLocalTerms
  flat := W.flat
  symm := fun Θ U V h => W.symm (Sym.ofP Θ) U V h

/-- A local action of the project as one of the Challenge. -/
def LocalAction.ofP (W : YMFlow.LocalAction N c Cj) : YMFlowChallenge.LocalAction N c Cj where
  toLocalTerms := LocalTerms.ofP W.toLocalTerms
  flat := W.flat
  symm := fun Θ U V h => W.symm (Sym.toP Θ) U V h

end LocalAction

section Perturbative

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

/-- Proposition p.perturbative, from the Challenge to the project. Its last clause quantifies existentially over
the limit actions, which are mapped; every other clause is the same proposition. -/
theorem isPerturbativeFlow_toP {K : YMFlowChallenge.Construction N ε} {q : ℕ} {a : ℕ → ℕ → ℝ}
    {W : ℕ → Fin (q + 1) → YMFlowChallenge.LocalAction N c Cj}
    (h : YMFlowChallenge.IsPerturbativeFlow K q a W) :
    YMFlow.IsPerturbativeFlow (Construction.toP K) q a (fun m i => LocalAction.toP (W m i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, Winf, ainf, hL⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun i => LocalAction.toP (Winf i), ainf, hL⟩

/-- Proposition p.perturbative, from the project to the Challenge. -/
theorem isPerturbativeFlow_ofP {K : YMFlowChallenge.Construction N ε} {q : ℕ} {a : ℕ → ℕ → ℝ}
    {W : ℕ → Fin (q + 1) → YMFlow.LocalAction N c Cj}
    (h : YMFlow.IsPerturbativeFlow (Construction.toP K) q a W) :
    YMFlowChallenge.IsPerturbativeFlow K q a (fun m i => LocalAction.ofP (W m i)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, Winf, ainf, hL⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun i => LocalAction.ofP (Winf i), ainf, hL⟩

end Perturbative

end YMFlowChallenge.Transport

end

noncomputable section

namespace YMFlowChallenge.Transport

set_option smartUnfolding false

section Flow

variable {N : ℕ} {ε : ℝ}

/-- A flow of the Challenge's construction `K` as a flow of the project's `Construction.toP K`. -/
def Flow.toP {K : YMFlowChallenge.Construction N ε} (F : YMFlowChallenge.Flow K) :
    YMFlow.Flow (Construction.toP K) where
  n := F.n
  one_le_n := F.one_le_n
  L' := F.L'
  dvd_L' := F.dvd_L'
  βs := F.βs
  lo := F.lo
  hi := F.hi
  H := F.H
  energy := F.energy
  data := fun m hm => AdmissibleData.toP (F.data m hm)
  rough := F.rough
  data0 := AdmissibleData.toP F.data0
  data0_E := F.data0_E
  data0_W := F.data0_W

/-- A flow of the project's `Construction.toP K` as a flow of the Challenge's construction `K`. -/
def Flow.ofP {K : YMFlowChallenge.Construction N ε} (F : YMFlow.Flow (Construction.toP K)) :
    YMFlowChallenge.Flow K where
  n := F.n
  one_le_n := F.one_le_n
  L' := F.L'
  dvd_L' := F.dvd_L'
  βs := F.βs
  lo := F.lo
  hi := F.hi
  H := F.H
  energy := F.energy
  data := fun m hm => AdmissibleData.ofP (F.data m hm)
  rough := F.rough
  data0 := AdmissibleData.ofP F.data0
  data0_E := F.data0_E
  data0_W := F.data0_W

end Flow

end YMFlowChallenge.Transport

end

noncomputable section

namespace YMFlowChallenge.Transport

set_option smartUnfolding false

section PertFlow

variable {N : ℕ} {ε : ℝ}

/-- A perturbative flow of the Challenge's construction `K` as one of the project's `Construction.toP K`. -/
def PertFlow.toP {K : YMFlowChallenge.Construction N ε} {q : ℕ} (F : YMFlowChallenge.M2.PertFlow K q) :
    YMFlow.M2.PertFlow (Construction.toP K) q where
  c := F.c
  Cj := F.Cj
  a := F.a
  W := fun m i => LocalAction.toP (F.W m i)
  Winf := fun i => LocalAction.toP (F.Winf i)
  ainf := F.ainf
  isFlow := isPerturbativeFlow_toP F.isFlow
  isLimit := F.isLimit

/-- A perturbative flow of the project's `Construction.toP K` as one of the Challenge's construction `K`. -/
def PertFlow.ofP {K : YMFlowChallenge.Construction N ε} {q : ℕ} (F : YMFlow.M2.PertFlow (Construction.toP K) q) :
    YMFlowChallenge.M2.PertFlow K q where
  c := F.c
  Cj := F.Cj
  a := F.a
  W := fun m i => LocalAction.ofP (F.W m i)
  Winf := fun i => LocalAction.ofP (F.Winf i)
  ainf := F.ainf
  isFlow := isPerturbativeFlow_ofP F.isFlow
  isLimit := F.isLimit

end PertFlow

end YMFlowChallenge.Transport

end

namespace YMFlowChallenge.Transport

open Lean Meta Elab Tactic

/-! ## The transport of a statement

`transport h using f₁ f₂ …` proves the goal `G` from `h : H`, where `G` and `H` are the same formula over the two
vocabularies. A part that is already the same up to reducible unfolding is closed by `h` at once. Otherwise both are
unfolded at the head (definitions of the namespaces `YMFlow`, `YMFlowChallenge` and `Bridge` only) until a connective
shows: at `∀ x : A, P x` (and at a function type) the bound variable is transported to the other side and the bodies
are compared; at `∃`, `∧`, `∨` and `Nonempty` the parts are transported one by one. A part with no connective is
closed by `h` itself when the kernel finds the two types definitionally equal, or else by one of the maps `fᵢ`
applied to `h`. The term built is an ordinary proof term, checked by the kernel; the tactic adds no axiom. -/

/-- Unfold the head of `e` while it is a definition of the project (Core or Bridge) or of the Challenge. -/
def unfoldOurs (e : Expr) : MetaM Expr := do
  let mut e ← whnfR (← instantiateMVars e)
  for _ in [0:64] do
    match e.getAppFn with
    | .const c _ =>
      let root := c.getRoot
      if root == `YMFlow || root == `YMFlowChallenge || root == `Bridge then
        match ← unfoldDefinition? e with
        | some e' => e ← whnfR e'
        | none => return e
      else return e
    | _ => return e
  return e

/-- Definitional equality, decided by the kernel (`false` if the kernel fails). -/
def kernelDefEq (a b : Expr) : MetaM Bool := do
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  if a.hasMVar || b.hasMVar then return false
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok r => return r
  | .error _ => return false

/-- Prove `goal` from `h`, by the rules above; `maps` are the fieldwise maps tried at a leaf. -/
def transportCore (maps : Array Name) : Nat → Expr → Expr → MetaM Expr
  | 0, goal, _ => throwError "transport: depth exhausted at{indentExpr goal}"
  | fuel + 1, goal, h => do
    let hTy ← inferType h
    if ← withNewMCtxDepth (withReducible (isDefEq goal hTy)) then return h
    let g ← unfoldOurs goal
    let t ← unfoldOurs hTy
    -- ∀ / →
    if g.isForall && t.isForall then
      return ← forallBoundedTelescope g (some 1) fun xs body => do
        let x := xs[0]!
        let y ← transportCore maps fuel t.bindingDomain! x
        let pf ← transportCore maps fuel body (mkApp h y)
        mkLambdaFVars xs pf
    -- ∧
    if g.isAppOfArity ``And 2 && t.isAppOfArity ``And 2 then
      let l ← transportCore maps fuel (g.getArg! 0) (mkApp3 (mkConst ``And.left) (t.getArg! 0) (t.getArg! 1) h)
      let r ← transportCore maps fuel (g.getArg! 1) (mkApp3 (mkConst ``And.right) (t.getArg! 0) (t.getArg! 1) h)
      return mkApp4 (mkConst ``And.intro) (g.getArg! 0) (g.getArg! 1) l r
    -- ∃
    if g.isAppOfArity ``Exists 2 && t.isAppOfArity ``Exists 2 then
      let some u := (g.getAppFn.constLevels!)[0]? | throwError "transport: Exists"
      let some v := (t.getAppFn.constLevels!)[0]? | throwError "transport: Exists"
      let A := g.getArg! 0; let p := g.getArg! 1
      let A' := t.getArg! 0; let p' := t.getArg! 1
      let pf ← withLocalDeclD `y A' fun y => do
        withLocalDeclD `hy (← whnfR (mkApp p' y)) fun hy => do
          let x ← transportCore maps fuel A y
          let px ← transportCore maps fuel (← whnfR (mkApp p x)) hy
          mkLambdaFVars #[y, hy] (mkApp4 (mkConst ``Exists.intro [u]) A p x px)
      return mkApp5 (mkConst ``Exists.elim [v]) A' p' goal h pf
    -- Nonempty
    if g.isAppOfArity ``Nonempty 1 && t.isAppOfArity ``Nonempty 1 then
      let u := (g.getAppFn.constLevels!)[0]!
      let v := (t.getAppFn.constLevels!)[0]!
      let A := g.getArg! 0; let A' := t.getArg! 0
      let pf ← withLocalDeclD `y A' fun y => do
        mkLambdaFVars #[y] (mkApp2 (mkConst ``Nonempty.intro [u]) A (← transportCore maps fuel A y))
      return mkApp4 (mkConst ``Nonempty.elim [v]) A' goal h pf
    -- ∨
    if g.isAppOfArity ``Or 2 && t.isAppOfArity ``Or 2 then
      let (a, b) := (g.getArg! 0, g.getArg! 1)
      let (a', b') := (t.getArg! 0, t.getArg! 1)
      let l ← withLocalDeclD `ha a' fun ha => do
        mkLambdaFVars #[ha] (mkApp3 (mkConst ``Or.inl) a b (← transportCore maps fuel a ha))
      let r ← withLocalDeclD `hb b' fun hb => do
        mkLambdaFVars #[hb] (mkApp3 (mkConst ``Or.inr) a b (← transportCore maps fuel b hb))
      return mkApp6 (mkConst ``Or.elim) a' b' goal h l r
    -- leaf: the same proposition or type, or a fieldwise map; the comparison is the kernel's own (the kernel checks
    -- the final term in any case), which unfolds the two copies of a definition without the elaborator's heuristics
    if ← kernelDefEq goal hTy then return h
    for f in maps do
      try
        let e ← mkAppM f #[h]
        if ← kernelDefEq goal (← instantiateMVars (← inferType e)) then return e
      catch _ => pure ()
    throwError "transport: no rule for the goal{indentExpr goal}\nfrom{indentExpr hTy}"

/-- `transport h using f₁ f₂ …`: close the goal from `h` (see above). -/
elab "transport " h:term " using " fs:ident* : tactic => withMainContext do
  let goal ← getMainTarget
  let h ← Term.elabTerm h none
  Term.synthesizeSyntheticMVarsNoPostponing
  let maps ← fs.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  -- the Challenge's and the project's copies of a structurally recursive definition (`flowLaw`, `Kseq`) are compared
  -- at a variable argument, where smart unfolding would stop the elaborator; the kernel unfolds them anyway
  let pf ← withOptions (fun o => o.setBool `smartUnfolding false) <|
    transportCore maps 200 goal (← instantiateMVars h)
  closeMainGoal `transport pf

end YMFlowChallenge.Transport
