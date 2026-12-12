import SpectralGapAndGhostObstructions

/-!
# Module 5: Formal Mechanization of All Version 1 Structural Obstructions (Defects B-G)
#           and Their Exact Repaired Finite-Lattice Counterparts

Standalone zero-Mathlib Lean 4.36.0 formalization over an arbitrary linearly ordered field `K`:
1. Defect B (v1 Lemma 3.1): Stationary vertex gauge mode on `2d` incident links refutes
   uniform heat-kernel domination `1 <= sum_{i=1}^{2d} p_i` once `2d < |E|`.
2. Defect C (v1 Lemma A.1): Correlated two-spin counterexample `Var(Phi) = 1 > 1/2 = (1^2+1^2)/4`,
   contrasted with the exact repaired product-measure 2-spin Efron-Stein / bounded-differences theorem.
3. Defect D (v1 Theorem 5.1): Commuting invariant semigroup forces exact OS isometry (zero decay)
   and admits a rational `3-4-5` Pythagorean non-symmetric orthogonal counterexample, contrasted with
   the exact repaired OS symmetry theorem under reflection intertwining `Theta * alpha = alpha^{-1} * Theta`.
4. Defect E (v1 Lemma 3.3): Periodic-torus wrap-around adjacency `2M - 1 ~ 0` has graph distance 1
   yet coordinate gap `2M - 1`, contrasted with the repaired two-sided buffer periodic separation bound.
5. Defect F (v1 Lemma 3.5): Endpoint-derivative counterexample `Phi(x) = x^2` with `Phi'(0) = 0`
   yet `|Phi(1) - Phi(0)| = 1 > 0`, contrasted with the repaired discrete path-integral Lipschitz bound.
6. Defect G (v1 Lemma 3.1): Finite-graph probability conservation forces `exists y, p(y) >= 1 / N`
   for EVERY row of ANY finite-graph heat kernel at ALL flow times `tau >= 0` (applied concretely to `P^m`).
-/

namespace AlmostRPFlow

set_option linter.unusedSectionVars false

section DefectAudit

variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
  [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]

/-- Theorem 5.1 (Defect B — Refutation of v1 Lemma 3.1 Gauge-Mode Domination):
    On any finite link graph with `N` links and `k = 2*d < N` incident links at a vertex,
    if each incident heat-kernel entry is bounded by the stationary value `1 / N` (or any `c` with
    `k * c < 1`), then `sum_{i=1}^k p_i < 1`, contradicting unit-norm gauge-mode stationarity `1 <= sum p_i`. -/
theorem defectB_gauge_mode_refutes_heat_domination {k N : Nat} (hkN : k < N)
    (p : Fin k → K) (hp : ∀ i : Fin k, p i ≤ (natK N)⁻¹) :
    sumN k p < 1 := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hN1 : 1 ≤ N := by omega
  have hN_ge1 : (1 : K) ≤ natK N := natK_ge_one hN1
  have hN_pos : (0 : K) < natK N := by grind
  have hN_ne : natK (K := K) N ≠ 0 := by grind
  have hN_inv_pos : 0 < (natK (K := K) N)⁻¹ := inv_pos_K hN_pos
  have hN_cancel : natK (K := K) N * (natK (K := K) N)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hN_ne
  have hconst_sum : ∀ (n : Nat) (c : K), sumN n (fun _ => c) = natK n * c := by
    intro n c
    induction n with
    | zero => simp [sumN, natK]; grind
    | succ j ih => simp only [sumN, natK]; rw [ih]; grind
  have hsum_le : sumN k p ≤ natK k * (natK N)⁻¹ := by
    have h1 : sumN k p ≤ sumN k (fun _ => (natK N)⁻¹) := sumN_le_sumN hp
    rw [hconst_sum k (natK N)⁻¹] at h1
    exact h1
  have hk_lt_N : natK (K := K) k < natK N := by
    have hstep : ∀ a b : Nat, a < b → natK (K := K) a < natK b := by
      intro a b hab
      have hdiff : b = a + (b - a) := by omega
      have hpos : 1 ≤ b - a := by omega
      have hadd : ∀ x y : Nat, natK (K := K) (x + y) = natK x + natK y := by
        intro x y
        induction y with
        | zero => simp [natK]; grind
        | succ m ihm => rw [Nat.add_succ]; simp only [natK]; rw [ihm]; grind
      rw [hdiff, hadd]
      have hge1 := natK_ge_one (K := K) hpos
      grind
    exact hstep k N hkN
  have hlt1 : natK (K := K) k * (natK (K := K) N)⁻¹ < 1 := by
    have hmul : 0 < (natK (K := K) N - natK k) * (natK N)⁻¹ :=
      mul_pos_K (by grind) hN_inv_pos
    have hexp : (natK (K := K) N - natK k) * (natK N)⁻¹ = 1 - natK k * (natK N)⁻¹ := by
      calc (natK (K := K) N - natK k) * (natK N)⁻¹
          = natK N * (natK N)⁻¹ - natK k * (natK N)⁻¹ := by grind
        _ = 1 - natK k * (natK N)⁻¹ := by rw [hN_cancel]
    grind
  grind

/-- Two-spin expectation and variance on `{0, 1}^2` (encoded as `Bool × Bool`). -/
def expTwoSpin (w00 w01 w10 w11 : K) (phi : Bool → Bool → K) : K :=
  w00 * phi false false + w01 * phi false true + w10 * phi true false + w11 * phi true true

def varTwoSpin (w00 w01 w10 w11 : K) (phi : Bool → Bool → K) : K :=
  let m := expTwoSpin w00 w01 w10 w11 phi
  w00 * ((phi false false - m) * (phi false false - m)) +
  w01 * ((phi false true - m) * (phi false true - m)) +
  w10 * ((phi true false - m) * (phi true false - m)) +
  w11 * ((phi true true - m) * (phi true true - m))

/-- Theorem 5.2 (Defect C — Refutation of v1 Lemma A.1 for Correlated Non-Product Measures):
    For `mu(0,0) = mu(1,1) = 1/2`, `mu(0,1) = mu(1,0) = 0`, and `Phi(s1, s2) = s1 + s2`:
    `E[Phi] = 1`, `Var(Phi) = 1`, `osc_1(Phi) = osc_2(Phi) = 1`, yet `(1/4)(1^2 + 1^2) = 1/2 < 1 = Var(Phi)`. -/
theorem defectC_correlated_twospin_refutes_lemmaA1 :
    let w00 : K := (2 : K)⁻¹
    let w01 : K := 0
    let w10 : K := 0
    let w11 : K := (2 : K)⁻¹
    let phi : Bool → Bool → K := fun s₁ s₂ => (if s₁ then 1 else 0) + (if s₂ then 1 else 0)
    expTwoSpin w00 w01 w10 w11 phi = 1 ∧
    varTwoSpin w00 w01 w10 w11 phi = 1 ∧
    absK (phi true false - phi false false) = 1 ∧
    absK (phi false true - phi false false) = 1 ∧
    (4 : K)⁻¹ * (1 * 1 + 1 * 1) < varTwoSpin w00 w01 w10 w11 phi := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h2c : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  have h4c : (4 : K) * (4 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  dsimp only [expTwoSpin, varTwoSpin]
  have hE : (2 : K)⁻¹ * (0 + 0) + 0 * (0 + 1) + 0 * (1 + 0) + (2 : K)⁻¹ * (1 + 1) = 1 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp; grind
  · simp only [↓reduceIte, Bool.false_eq_true]
    rw [hE]; grind
  · simp only [↓reduceIte, Bool.false_eq_true]
    have h1 : (1 + 0 : K) - (0 + 0) = 1 := by grind
    rw [h1]; exact absK_of_nonneg (by grind)
  · simp only [↓reduceIte, Bool.false_eq_true]
    have h1 : (0 + 1 : K) - (0 + 0) = 1 := by grind
    rw [h1]; exact absK_of_nonneg (by grind)
  · simp only [↓reduceIte, Bool.false_eq_true]
    rw [hE]
    have hV : (2 : K)⁻¹ * ((0 + 0 - 1) * (0 + 0 - 1)) + 0 * ((0 + 1 - 1) * (0 + 1 - 1)) +
              0 * ((1 + 0 - 1) * (1 + 0 - 1)) + (2 : K)⁻¹ * ((1 + 1 - 1) * (1 + 1 - 1)) = 1 := by grind
    rw [hV]
    have hpos4 : (0 : K) < 4 := by grind
    have hhalf : (4 : K)⁻¹ * (1 * 1 + 1 * 1) = (2 : K)⁻¹ := by grind
    rw [hhalf]
    have hdiff : (0 : K) < 1 - (2 : K)⁻¹ := by
      have hi : 0 < (2 : K)⁻¹ := inv_pos_K (by grind : (0 : K) < 2)
      grind
    grind

/-- Theorem 5.3 (Defect C Repaired — Exact Product-Measure Two-Spin Bounded-Differences Bound):
    For ANY product measure `(1 - p, p) ⊗ (1 - q, q)` (`0 <= p, q <= 1`) on `{0, 1}^2` and ANY
    `Phi : Bool → Bool → K` with coordinate oscillations bounded by `c1, c2 >= 0`:
      `Var_{mu_1 ⊗ mu_2}(Phi) <= (1/4) * (c1^2 + c2^2)`. -/
theorem defectC_repaired_product_twospin_variance_bound {p q c₁ c₂ : K}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (phi : Bool → Bool → K)
    (hosc1_f : absK (phi true false - phi false false) ≤ c₁)
    (hosc1_t : absK (phi true true - phi false true) ≤ c₁)
    (hosc2_f : absK (phi false true - phi false false) ≤ c₂)
    (hosc2_t : absK (phi true true - phi true false) ≤ c₂) :
    varTwoSpin ((1 - p) * (1 - q)) ((1 - p) * q) (p * (1 - q)) (p * q) phi ≤
    (4 : K)⁻¹ * (c₁ * c₁ + c₂ * c₂) := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h4c : (4 : K) * (4 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  -- Exact law of total variance on {0, 1}^2:
  -- Var(Phi) = (1-p)*q*(1-q)*(b-a)^2 + p*q*(1-q)*(d-c)^2 + p*(1-p)*((1-q)*(c-a) + q*(d-b))^2
  let a := phi false false
  let b := phi false true
  let c := phi true false
  let d := phi true true
  have htot :
      varTwoSpin ((1 - p) * (1 - q)) ((1 - p) * q) (p * (1 - q)) (p * q) phi =
      (1 - p) * (q * (1 - q)) * ((b - a) * (b - a)) +
      p * (q * (1 - q)) * ((d - c) * (d - c)) +
      (p * (1 - p)) * (((1 - q) * (c - a) + q * (d - b)) * ((1 - q) * (c - a) + q * (d - b))) := by
    unfold varTwoSpin expTwoSpin
    dsimp only [a, b, c, d]
    grind
  rw [htot]
  -- Bound x*(1-x) <= 1/4 for all x: 1/4 - x*(1-x) = (1/2 - x)^2 >= 0!
  have hquad_quarter : ∀ x : K, x * (1 - x) ≤ (4 : K)⁻¹ := by
    intro x
    have h2c : (2 : K) * (2 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
    have hsq := sq_nonneg_K ((2 : K)⁻¹ - x)
    have h4eq : (2 : K)⁻¹ * (2 : K)⁻¹ = (4 : K)⁻¹ := by grind
    grind
  have hsq_le : ∀ {u B : K}, 0 ≤ B → absK u ≤ B → u * u ≤ B * B := by
    intro u B hB hu
    have h1 := (absK_le_iff.mp hu).1
    have h2 := (absK_le_iff.mp hu).2
    have hm := mul_nonneg_K (by grind : 0 ≤ B - u) (by grind : 0 ≤ B + u)
    grind
  have hba2 : (b - a) * (b - a) ≤ c₂ * c₂ := hsq_le hc₂ hosc2_f
  have hdc2 : (d - c) * (d - c) ≤ c₂ * c₂ := hsq_le hc₂ hosc2_t
  have hmix_abs : absK ((1 - q) * (c - a) + q * (d - b)) ≤ c₁ := by
    have h1 := absK_add_le ((1 - q) * (c - a)) (q * (d - b))
    rw [absK_mul, absK_mul, absK_of_nonneg (by grind : 0 ≤ 1 - q), absK_of_nonneg hq0] at h1
    have h2 := mul_le_mul_nonneg_left_K hosc1_f (by grind : 0 ≤ 1 - q)
    have h3 := mul_le_mul_nonneg_left_K hosc1_t hq0
    grind
  have hmix2 : ((1 - q) * (c - a) + q * (d - b)) * ((1 - q) * (c - a) + q * (d - b)) ≤ c₁ * c₁ :=
    hsq_le hc₁ hmix_abs
  have hqnn : 0 ≤ q * (1 - q) := mul_nonneg_K hq0 (by grind)
  have hpnn : 0 ≤ p * (1 - p) := mul_nonneg_K hp0 (by grind)
  have ht1 : (1 - p) * (q * (1 - q)) * ((b - a) * (b - a)) ≤ (1 - p) * (4 : K)⁻¹ * (c₂ * c₂) := by
    have h1 := mul_le_mul_nonneg_left_K hba2 (mul_nonneg_K (by grind : 0 ≤ 1 - p) hqnn)
    have h2 := mul_le_mul_nonneg_right_K (mul_le_mul_nonneg_left_K (hquad_quarter q) (by grind : 0 ≤ 1 - p)) (sq_nonneg_K c₂)
    grind
  have ht2 : p * (q * (1 - q)) * ((d - c) * (d - c)) ≤ p * (4 : K)⁻¹ * (c₂ * c₂) := by
    have h1 := mul_le_mul_nonneg_left_K hdc2 (mul_nonneg_K hp0 hqnn)
    have h2 := mul_le_mul_nonneg_right_K (mul_le_mul_nonneg_left_K (hquad_quarter q) hp0) (sq_nonneg_K c₂)
    grind
  have ht3 : (p * (1 - p)) * (((1 - q) * (c - a) + q * (d - b)) * ((1 - q) * (c - a) + q * (d - b))) ≤
             (4 : K)⁻¹ * (c₁ * c₁) := by
    have h1 := mul_le_mul_nonneg_left_K hmix2 hpnn
    have h2 := mul_le_mul_nonneg_right_K (hquad_quarter p) (sq_nonneg_K c₁)
    grind
  grind

/-- Theorem 5.4 (Defect D — Commuting Invariant Evolution Forces OS Isometry, Zero Decay):
    If linear operator `A` commutes with `Theta` (`A (Theta f) = Theta (A f)`) and leaves the
    bilinear form `W` invariant (`⟨A u, W (A v)⟩ = ⟨u, W v⟩`), then `A` is an exact OS isometry:
      `⟨Theta(A f), W (A f)⟩ = ⟨Theta f, W f⟩` (no exponential decay can be extracted!). -/
theorem defectD_commuting_invariance_forces_isometry {M : Nat}
    (W : Fin (2 * M) → Fin (2 * M) → K)
    (A : (Fin (2 * M) → K) → (Fin (2 * M) → K))
    (hcomm : ∀ f, thetaAct (A f) = A (thetaAct f))
    (hinv : ∀ u v, innerN (A u) (matVec W (A v)) = innerN u (matVec W v))
    (f : Fin (2 * M) → K) :
    osForm W (A f) (A f) = osForm W f f := by
  rw [osForm_eq_inner_matVec, osForm_eq_inner_matVec, hcomm f, hinv (thetaAct f) f]

/-- Concrete 2×2 Pythagorean orthogonal rotation matrix `U = [[3/5, -4/5], [4/5, 3/5]]`. -/
def rot345 (i j : Fin 2) : K :=
  if i.val = 0 then (if j.val = 0 then 3 * (5 : K)⁻¹ else -(4 * (5 : K)⁻¹))
  else (if j.val = 0 then 4 * (5 : K)⁻¹ else 3 * (5 : K)⁻¹)

/-- Theorem 5.5 (Defect D — Explicit Rational Non-Symmetric Orthogonal Counterexample to v1 Theorem 5.1):
    With `Theta = id` and `W = I_2`, `U = [[3/5, -4/5], [4/5, 3/5]]` preserves the inner product
    (`||U v||_2^2 = ||v||_2^2`) and commutes with `Theta = id`, yet `U(0, 1) = -4/5 != 4/5 = U(1, 0)`
    (non-symmetric!), refuting v1 Theorem 5.1's claim that commutation + invariance gives a self-adjoint `H >= 0`. -/
theorem defectD_pythagorean_rotation_counterexample :
    (∀ v : Fin 2 → K, sqNormN (matVec (rot345 (K := K)) v) = sqNormN v) ∧
    rot345 (K := K) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ rot345 (K := K) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have h5c : (5 : K) * (5 : K)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel (by grind)
  refine ⟨?_, ?_⟩
  · intro v
    unfold sqNormN innerN matVec rot345
    simp [sumN]; grind
  · unfold rot345
    simp only [↓reduceIte, Nat.one_ne_zero]
    intro heq
    have h8 : (8 : K) * (5 : K)⁻¹ = 0 := by grind
    have h8pos : (0 : K) < 8 * (5 : K)⁻¹ := mul_pos_K (by grind : (0 : K) < 8) (inv_pos_K (by grind : (0 : K) < 5))
    grind

/-- Theorem 5.6 (Defect D Repaired — Exact OS Symmetry from Reflection Intertwining `Theta * A = A_inv * Theta`):
    When `A` and `A_inv` satisfy the TRUE Osterwalder-Schrader reflection intertwining relation
    `Theta (A f) = A_inv (Theta f)` together with invariance `⟨A_inv u, W v⟩ = ⟨u, W (A v)⟩`,
    the induced operator `A` is EXACTLY SYMMETRIC for the OS form:
      `osForm W (A f) g = osForm W f (A g)`. -/
theorem defectD_repaired_reflection_intertwining_symmetry {M : Nat}
    (W : Fin (2 * M) → Fin (2 * M) → K)
    (A Ainv : (Fin (2 * M) → K) → (Fin (2 * M) → K))
    (hintertwine : ∀ f, thetaAct (A f) = Ainv (thetaAct f))
    (hadj : ∀ u v, innerN (Ainv u) (matVec W v) = innerN u (matVec W (A v)))
    (f g : Fin (2 * M) → K) :
    osForm W (A f) g = osForm W f (A g) := by
  rw [osForm_eq_inner_matVec, osForm_eq_inner_matVec, hintertwine f, hadj (thetaAct f) g]

/-- Theorem 5.7 (Defect E — Periodic Torus Wrap-Around Adjacency Refutes v1 Lemma 3.3):
    For every `M >= 2`, the boundary site `x = 2*M - 1 ∈ H_+` and `y = 0 ∈ H_-` are adjacent
    on the periodic ring `Z_{2M}` (`(x + 1) % (2*M) = y`, periodic distance 1), yet their
    naive linear separation is `natDist x y = 2*M - 1 > 1`! -/
theorem defectE_periodic_torus_wrap_refutes_lemma33 {M : Nat} (hM : 2 ≤ M) :
    let x : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
    let y : Fin (2 * M) := ⟨0, by omega⟩
    M ≤ x.val ∧ y.val < M ∧
    (x.val + 1) % (2 * M) = y.val ∧
    natDist x.val y.val = 2 * M - 1 ∧
    1 < natDist x.val y.val := by
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · have h1 : 2 * M - 1 + 1 = 2 * M := by omega
    rw [h1, Nat.mod_self]
  · unfold natDist
    have hnot : ¬(2 * M - 1 ≤ 0) := by omega
    simp only [hnot, ↓reduceIte]; omega
  · unfold natDist
    have hnot : ¬(2 * M - 1 ≤ 0) := by omega
    simp only [hnot, ↓reduceIte]; omega

/-- Periodic ring distance on `Z_{2M}`: `min(|x - y|, 2M - |x - y|)`. -/
def periodicDist (M : Nat) (x y : Fin (2 * M)) : Nat :=
  let d := natDist x.val y.val
  if d ≤ 2 * M - d then d else 2 * M - d

/-- Theorem 5.8 (Defect E Repaired — Two-Sided Buffer Guarantees Periodic Separation >= d + 1):
    For EVERY `x` in the two-sided buffered window `M + d <= x < 2*M - d` and EVERY `y < M` (`y ∈ H_-`),
    the TRUE periodic distance satisfies `d + 1 <= periodicDist M x y`! -/
theorem defectE_repaired_two_sided_periodic_distance {M d : Nat}
    {x y : Fin (2 * M)} (hx1 : M + d ≤ x.val) (hx2 : x.val + d < 2 * M) (hy : y.val < M) :
    d + 1 ≤ periodicDist M x y := by
  unfold periodicDist natDist
  have hnot : ¬(x.val ≤ y.val) := by omega
  simp only [hnot, ↓reduceIte]
  split <;> omega

/-- Theorem 5.9 (Defect F — Endpoint-Derivative Counterexample Refuting v1 Lemma 3.5):
    For the nonlinear quadratic map `Phi(x) = x^2` with derivative `Phi'(x) = 2*x`,
    at endpoint `x_0 = 0`, `Phi'(0) = 0`, yet `|Phi(1) - Phi(0)| = 1 > 0 = |Phi'(0)| * |1 - 0|`. -/
theorem defectF_endpoint_jacobian_refutes_lemma35 :
    let Phi : K → K := fun x => x * x
    let dPhi : K → K := fun x => 2 * x
    absK (dPhi 0) * absK (1 - 0) = 0 ∧
    absK (Phi 1 - Phi 0) = 1 ∧
    absK (dPhi 0) * absK (1 - 0) < absK (Phi 1 - Phi 0) := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  dsimp only
  have h0 : (2 : K) * 0 = 0 := by grind
  have h1 : (1 : K) * 1 - 0 * 0 = 1 := by grind
  rw [h0, h1, absK_of_nonneg (le_refl_K 0), absK_of_nonneg (by grind : (0 : K) ≤ 1)]
  refine ⟨by grind, rfl, by grind⟩

/-- Theorem 5.10 (Defect F Repaired — Uniform-Lipschitz Discrete Path-Integral Oscillation Bound):
    Along ANY discrete path `gamma : Fin (n + 1) → K` where every step satisfies
    `|Phi(gamma(k+1)) - Phi(gamma(k))| <= L * |gamma(k+1) - gamma(k)|` (`L >= 0`),
    telescoping gives `|Phi(gamma(n)) - Phi(gamma(0))| <= L * sum_{k=0}^{n-1} |gamma(k+1) - gamma(k)|`. -/
theorem defectF_repaired_path_lipschitz_bound {n : Nat} {L : K} (_hL : 0 ≤ L)
    (Phi : K → K) (gamma : Fin (n + 1) → K)
    (hstep : ∀ k : Fin n,
      absK (Phi (gamma k.succ) - Phi (gamma k.castSucc)) ≤
      L * absK (gamma k.succ - gamma k.castSucc)) :
    absK (Phi (gamma ⟨n, Nat.lt_succ_self n⟩) - Phi (gamma ⟨0, Nat.zero_lt_succ n⟩)) ≤
    L * sumN n (fun k => absK (gamma k.succ - gamma k.castSucc)) := by
  induction n with
  | zero =>
    simp only [sumN]
    have hz : Phi (gamma ⟨0, Nat.lt_succ_self 0⟩) - Phi (gamma ⟨0, Nat.zero_lt_succ 0⟩) = 0 := by grind
    rw [hz, absK_of_nonneg (le_refl_K 0)]; grind
  | succ m ih =>
    let gamma' : Fin (m + 1) → K := fun i => gamma i.castSucc
    have hrec := ih gamma' (fun k => hstep k.castSucc)
    have htri := absK_add_le
      (Phi (gamma ⟨m, by omega⟩) - Phi (gamma ⟨0, Nat.zero_lt_succ (m + 1)⟩))
      (Phi (gamma ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) - Phi (gamma ⟨m, by omega⟩))
    have htele : (Phi (gamma ⟨m, by omega⟩) - Phi (gamma ⟨0, Nat.zero_lt_succ (m + 1)⟩)) +
                 (Phi (gamma ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) - Phi (gamma ⟨m, by omega⟩)) =
                 Phi (gamma ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) - Phi (gamma ⟨0, Nat.zero_lt_succ (m + 1)⟩) := by
      grind
    rw [htele] at htri
    have hlast := hstep ⟨m, Nat.lt_succ_self m⟩
    have hsum_step : sumN (m + 1) (fun k => absK (gamma k.succ - gamma k.castSucc)) =
        sumN m (fun k => absK (gamma' k.succ - gamma' k.castSucc)) +
        absK (gamma (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ -
              gamma (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc) := rfl
    rw [hsum_step]
    have h0eq : gamma' ⟨0, Nat.zero_lt_succ m⟩ = gamma ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
    have hmeq : gamma' ⟨m, Nat.lt_succ_self m⟩ = gamma ⟨m, by omega⟩ := rfl
    have hsucc_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    have hcast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).castSucc = ⟨m, by omega⟩ := rfl
    rw [h0eq, hmeq] at hrec
    rw [hsucc_eq, hcast_eq] at hlast
    grind

/-- Theorem 5.11 (Defect G — Finite-Graph Stationary Heat-Kernel Lower Floor `>= 1 / N`):
    For EVERY finite `N >= 1` and EVERY probability distribution `p : Fin N → K` with `sum p = 1`,
    there ALWAYS exists a vertex `y : Fin N` with `(natK N)⁻¹ <= p y`!
    Thus pointwise heat-kernel decay to `0` without subtracting the stationary `1/N` mode is
    impossible on any finite graph. -/
theorem defectG_finite_graph_stationary_floor {N : Nat} (hN : 1 ≤ N) (p : Fin N → K)
    (hsum : sumN N p = 1) :
    ∃ y : Fin N, (natK N)⁻¹ ≤ p y := by
  have h01 : (0 : K) < 1 := Lean.Grind.OrderedRing.zero_lt_one
  have hN_ge1 : (1 : K) ≤ natK N := natK_ge_one hN
  have hN_ne : natK (K := K) N ≠ 0 := by grind
  have hN_cancel : natK (K := K) N * (natK (K := K) N)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hN_ne
  by_cases hex : ∃ y : Fin N, (natK N)⁻¹ ≤ p y
  · exact hex
  · exfalso
    have hall : ∀ y : Fin N, p y < (natK N)⁻¹ := by
      intro y
      by_cases hle : (natK N)⁻¹ ≤ p y
      · exfalso; exact hex ⟨y, hle⟩
      · grind
    have hstrict_sum : ∀ (n : Nat) (h1 : 1 ≤ n) (f : Fin n → K) (c : K),
        (∀ i, f i < c) → sumN n f < natK n * c := by
      intro n
      induction n with
      | zero => intro h1; omega
      | succ k ih =>
        intro _ f c hf
        cases k with
        | zero =>
          simp only [sumN, natK]
          have h0 := hf ⟨0, Nat.lt_succ_self 0⟩
          grind
        | succ m =>
          have hrec := ih (by omega) (fun i => f i.castSucc) c (fun i => hf i.castSucc)
          have hlast := hf ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
          simp only [sumN, natK] at hrec ⊢
          grind
    have hlt := hstrict_sum N hN p (natK N)⁻¹ hall
    rw [hsum, hN_cancel] at hlt
    grind

/-- Theorem 5.12 (Defect G Concrete Corollary on `P^m`):
    For EVERY finite chain `2*M` (`M >= 1`), EVERY step count `m >= 0`, `0 <= tau <= 1/2`, and
    EVERY starting site `x`, there ALWAYS exists `y` with `(2*M)⁻¹ <= P^m(x, y)`. -/
theorem defectG_heatPowMatNeumann_stationary_floor {M : Nat} (hM : 1 ≤ M) {tau : K}
    (_ht0 : 0 ≤ tau) (_ht1 : 2 * tau ≤ 1) (m : Nat) (x : Fin (2 * M)) :
    ∃ y : Fin (2 * M), (natK (2 * M))⁻¹ ≤ heatPowMatNeumann M tau m x y := by
  apply defectG_finite_graph_stationary_floor (by omega)
  have hconst1 : ∀ k, heatIterNeumann (M := M) tau k (fun _ : Fin (2 * M) => (1 : K)) =
                      fun _ : Fin (2 * M) => (1 : K) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold heatIterNeumann; rw [ih]; funext z
      rw [heatStepNeumann_eval hM]
      split
      · grind
      · split <;> grind
  have hv := congrFun (heatPowMatNeumann_vec tau m (fun _ : Fin (2 * M) => (1 : K))) x
  have hsum1 : sumN (2 * M) (fun y => heatPowMatNeumann M tau m x y) =
               matVec (heatPowMatNeumann M tau m) (fun _ : Fin (2 * M) => (1 : K)) x := by
    unfold matVec; apply sumN_congr; intro y; grind
  rw [hsum1, hv, hconst1 m]

end DefectAudit

end AlmostRPFlow
