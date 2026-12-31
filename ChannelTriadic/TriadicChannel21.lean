import ChannelTriadic.ChannelGraph

/-!
  ChannelTriadic.TriadicChannel21 —
  Locking `7` and `21` across three independent zero-axiom discrete structures AND closing
  Open Frontier #1 (Universal Tri-Partition Optimality for ALL `m : Nat` on `Omega_m = {1..6m+3}`):

    1. Pure additive pairwise channel count (`edgeCount n = n*(n-1)/2`, zero `/2`, zero `-`):
       `2 * edgeCount (n + 1) = (n + 1) * n`, with exact landmarks `edgeCount 2 = 1`,
       `edgeCount 3 = 3`, `edgeCount 4 = 6` (`|S3|`, `kappa = 6`), and `edgeCount 7 = 21` (`K_7`).
    2. Exact `S3` signed parity volume over `DZ` (zero `Nat.sub`):
       - General formula `det3_triadic_orbit`: for `[(a,b,c), (b,a,c), (c,a,b)]`,
         `det3 = (a - b) * (b - c) * (a + b + c)` (swapping rows 1 & 2 negates it).
       - Instantiated on `[2, 1, 4]` (row sum `7`): `det3 = -21`, mirror swap = `+21`.
       - Negative controls: repeated entries (`[2, 2, 4]`) or zero row sum (`[1, 2, -3]`) collapse `det3` to `0`.
    3. **Universal Tri-Partition Optimality for ALL `m : Nat` on `Omega_m = {1, ..., 6m + 3}`**:
       - Subtraction-free `distNat` and exact mod-3 class distance sums `classSum m 1 p`,
         `classSum m 2 p`, `classSum m 3 p` over `j = 0, ..., 2*m` (`2m + 1` sites per class).
       - Integer balance variance `triVariance S1 S2 S3 = (S1 - S2)^2 + (S2 - S3)^2 + (S3 - S1)^2`
         in `DZ`.
       - **Exact center (`p* = 3*m + 2` in `C2`):**
         `(S1, S2, S3) = (3*m*(m+1) + 1, 3*m*(m+1), 3*m*(m+1) + 1)` — balanced wings with exact
         Phantom Middle defect `1` and `V(p*) = 2`.
       - **Universal strict optimality (`universal_tripartition_optimality`):**
         For EVERY `m : Nat` and EVERY `p` in `Omega_m = {1, ..., 6m + 3}` with `p != 3*m + 2`,
         `V(p) >= 6 > 2 = V(3*m + 2)`.
       - Concrete `Omega_3` instantiation (`m = 3`): `|Omega_3| = 21`, class size `7`, unique
         minimizer `p* = 11`, exact distance sums `(37, 36, 37)`, `V(11) = 2`, `V(10) = 6`, `V(12) = 6`.
    4. **Triple-Lock Witness (`channel_21_triple_lock`):**
       Kernel-checked equality tying `K_7` pairwise channels (`edgeCount 7`), `|det3([2, 1, 4])|`,
       and `|Omega_3|` to `21`, alongside the 21-path cut-resistant channel witness.

  Zero Mathlib, zero axioms, zero transitive NatOps, zero Quot, zero decide, zero macros.
-/

set_option genInjectivity false

namespace ChannelTriadic

/-! ## Section 1: Pure Additive Pairwise Channel Count (`edgeCount`, zero `/2`, zero `-`) -/

def edgeCount : Nat → Nat
  | 0     => 0
  | n + 1 => edgeCount n + n

def tri : Nat → Nat
  | 0     => 0
  | n + 1 => tri n + (n + 1)

theorem tri_eq_edgeCount_succ (n : Nat) : tri n = edgeCount (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tri n + (n + 1) = edgeCount (n + 1) + (n + 1)
    rw [ih]

theorem tri_eq_edgeCount_add (n : Nat) : tri n = edgeCount n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tri n + (n + 1) = (edgeCount n + n) + (n + 1)
    rw [ih]

theorem two_mul_edgeCount : ∀ n : Nat, 2 * edgeCount (n + 1) = (n + 1) * n
  | 0     => rfl
  | n + 1 => by
    change 2 * (edgeCount (n + 1) + (n + 1)) = (n + 2) * (n + 1)
    rw [nat_mul_add 2 (edgeCount (n + 1)) (n + 1), two_mul_edgeCount n]
    have h1 : (n + 1) * n + 2 * (n + 1) = (n + 1) * (n + 2) := by
      rw [nat_mul_comm 2 (n + 1), ← nat_mul_add (n + 1) n 2]
    rw [h1, nat_mul_comm]

theorem two_mul_tri (n : Nat) : 2 * tri n = n * (n + 1) := by
  rw [tri_eq_edgeCount_succ n, two_mul_edgeCount n, nat_mul_comm]

theorem six_mul_tri (n : Nat) : 6 * tri n = 3 * (n * (n + 1)) := by
  have h6 : 6 * tri n = 3 * (2 * tri n) := nat_mul_assoc 3 2 (tri n)
  rw [h6, two_mul_tri n]

theorem edgeCount_2 : edgeCount 2 = 1  := rfl
theorem edgeCount_3 : edgeCount 3 = 3  := rfl
theorem edgeCount_4 : edgeCount 4 = 6  := rfl
theorem edgeCount_7 : edgeCount 7 = 21 := rfl

/-! ## Section 2: Exact `S3` Signed Parity Volume Over `DZ` (Zero `Nat.sub`) -/

def det3DZ (r1 r2 r3 : DZ × DZ × DZ) : DZ :=
  let (a1, a2, a3) := r1
  let (b1, b2, b3) := r2
  let (c1, c2, c3) := r3
  DZ.add
    (DZ.sub (DZ.mul a1 (DZ.sub (DZ.mul b2 c3) (DZ.mul b3 c2)))
            (DZ.mul a2 (DZ.sub (DZ.mul b1 c3) (DZ.mul b3 c1))))
    (DZ.mul a3 (DZ.sub (DZ.mul b1 c2) (DZ.mul b2 c1)))

private theorem dz_add_left_comm (a b c : DZ) :
    DZ.eq (DZ.add a (DZ.add b c)) (DZ.add b (DZ.add a c)) :=
  DZ.eq_trans (DZ.eq_symm (DZ.add_assoc a b c))
    (DZ.eq_trans (DZ.add_congr (DZ.add_comm a b) (DZ.eq_refl c)) (DZ.add_assoc b a c))

private theorem dz_add_add_add_comm (a b c d : DZ) :
    DZ.eq (DZ.add (DZ.add a b) (DZ.add c d)) (DZ.add (DZ.add a c) (DZ.add b d)) :=
  DZ.eq_trans (DZ.add_assoc a b (DZ.add c d))
    (DZ.eq_trans (DZ.add_congr (DZ.eq_refl a) (dz_add_left_comm b c d))
      (DZ.eq_symm (DZ.add_assoc a c (DZ.add b d))))

private theorem dz_eq_of_eq {a b : DZ} (h : a = b) : DZ.eq a b :=
  Eq.subst (motive := fun x => DZ.eq a x) h (DZ.eq_refl a)

private theorem dz_neg_add_eq (a b : DZ) :
    DZ.eq (DZ.neg (DZ.add a b)) (DZ.add (DZ.neg a) (DZ.neg b)) :=
  dz_eq_of_eq (DZ.neg_add a b)

private theorem dz_ofNat_add_eq (a b : Nat) :
    DZ.eq (DZ.ofNat (a + b)) (DZ.add (DZ.ofNat a) (DZ.ofNat b)) :=
  dz_eq_of_eq (DZ.ofNat_add a b)

private theorem dz_neg_sub (a b : DZ) : DZ.eq (DZ.neg (DZ.sub a b)) (DZ.sub b a) :=
  DZ.eq_trans (dz_neg_add_eq a (DZ.neg b)) (DZ.add_comm (DZ.neg a) b)

private theorem dz_neg_mul_neg (a b : DZ) : DZ.eq (DZ.mul (DZ.neg a) (DZ.neg b)) (DZ.mul a b) :=
  DZ.eq_trans (DZ.neg_mul a (DZ.neg b)) (DZ.eq_trans (DZ.neg_congr (DZ.mul_neg a b)) (DZ.eq_refl _))

private theorem dz_mul_left_comm (a b c : DZ) :
    DZ.eq (DZ.mul a (DZ.mul b c)) (DZ.mul b (DZ.mul a c)) :=
  DZ.eq_trans (DZ.eq_symm (DZ.mul_assoc a b c))
    (DZ.eq_trans (DZ.mul_congr_left c (DZ.mul_comm a b)) (DZ.mul_assoc b a c))

/-- Swapping rows 1 and 2 negates `det3DZ` (chiral mirror pair `-21 <-> +21`). -/
theorem det3DZ_swap12 (r1 r2 r3 : DZ × DZ × DZ) :
    DZ.eq (det3DZ r2 r1 r3) (DZ.neg (det3DZ r1 r2 r3)) := by
  let (a1, a2, a3) := r1
  let (b1, b2, b3) := r2
  let (c1, c2, c3) := r3
  -- Direct polynomial identity over DZ: expand both sides into the 6 signed monomials
  have expand (x1 x2 x3 y1 y2 y3 z1 z2 z3 : DZ) :
      DZ.eq (det3DZ (x1, x2, x3) (y1, y2, y3) (z1, z2, z3))
            (DZ.add (DZ.add (DZ.mul x1 (DZ.mul y2 z3))
                            (DZ.add (DZ.mul x2 (DZ.mul y3 z1)) (DZ.mul x3 (DZ.mul y1 z2))))
                    (DZ.neg (DZ.add (DZ.mul x1 (DZ.mul y3 z2))
                                    (DZ.add (DZ.mul x2 (DZ.mul y1 z3)) (DZ.mul x3 (DZ.mul y2 z1)))))) := by
    have t1 : DZ.eq (DZ.mul x1 (DZ.sub (DZ.mul y2 z3) (DZ.mul y3 z2)))
                    (DZ.add (DZ.mul x1 (DZ.mul y2 z3)) (DZ.neg (DZ.mul x1 (DZ.mul y3 z2)))) :=
      DZ.eq_trans (DZ.mul_sub x1 _ _) (DZ.eq_refl _)
    have t2 : DZ.eq (DZ.neg (DZ.mul x2 (DZ.sub (DZ.mul y1 z3) (DZ.mul y3 z1))))
                    (DZ.add (DZ.mul x2 (DZ.mul y3 z1)) (DZ.neg (DZ.mul x2 (DZ.mul y1 z3)))) :=
      DZ.eq_trans (DZ.neg_congr (DZ.mul_sub x2 _ _)) (dz_neg_sub _ _)
    have t3 : DZ.eq (DZ.mul x3 (DZ.sub (DZ.mul y1 z2) (DZ.mul y2 z1)))
                    (DZ.add (DZ.mul x3 (DZ.mul y1 z2)) (DZ.neg (DZ.mul x3 (DZ.mul y2 z1)))) :=
      DZ.mul_sub x3 _ _
    have h12 := DZ.eq_trans (DZ.add_congr t1 t2) (dz_add_add_add_comm _ _ _ _)
    have h123 := DZ.eq_trans (DZ.add_congr h12 t3) (dz_add_add_add_comm _ _ _ _)
    have hpos : DZ.eq (DZ.add (DZ.add (DZ.mul x1 (DZ.mul y2 z3)) (DZ.mul x2 (DZ.mul y3 z1))) (DZ.mul x3 (DZ.mul y1 z2)))
                      (DZ.add (DZ.mul x1 (DZ.mul y2 z3)) (DZ.add (DZ.mul x2 (DZ.mul y3 z1)) (DZ.mul x3 (DZ.mul y1 z2)))) :=
      DZ.add_assoc _ _ _
    have hneg : DZ.eq (DZ.add (DZ.add (DZ.neg (DZ.mul x1 (DZ.mul y3 z2))) (DZ.neg (DZ.mul x2 (DZ.mul y1 z3))))
                              (DZ.neg (DZ.mul x3 (DZ.mul y2 z1))))
                      (DZ.neg (DZ.add (DZ.mul x1 (DZ.mul y3 z2))
                                      (DZ.add (DZ.mul x2 (DZ.mul y1 z3)) (DZ.mul x3 (DZ.mul y2 z1))))) :=
      DZ.eq_trans (DZ.add_assoc _ _ _)
        (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.eq_symm (dz_neg_add_eq _ _))) (DZ.eq_symm (dz_neg_add_eq _ _)))
    exact DZ.eq_trans h123 (DZ.add_congr hpos hneg)
  have hL := expand b1 b2 b3 a1 a2 a3 c1 c2 c3
  have hR := DZ.eq_trans (DZ.neg_congr (expand a1 a2 a3 b1 b2 b3 c1 c2 c3)) (dz_neg_sub _ _)
  have hP1 : DZ.eq (DZ.add (DZ.mul b1 (DZ.mul a2 c3)) (DZ.add (DZ.mul b2 (DZ.mul a3 c1)) (DZ.mul b3 (DZ.mul a1 c2))))
                   (DZ.add (DZ.mul a1 (DZ.mul b3 c2)) (DZ.add (DZ.mul a2 (DZ.mul b1 c3)) (DZ.mul a3 (DZ.mul b2 c1)))) :=
    DZ.eq_trans (DZ.add_congr (dz_mul_left_comm b1 a2 c3)
      (DZ.add_congr (dz_mul_left_comm b2 a3 c1) (dz_mul_left_comm b3 a1 c2)))
      (DZ.eq_trans (DZ.eq_symm (DZ.add_assoc _ _ _)) (DZ.add_comm _ _))
  have hP2 : DZ.eq (DZ.add (DZ.mul b1 (DZ.mul a3 c2)) (DZ.add (DZ.mul b2 (DZ.mul a1 c3)) (DZ.mul b3 (DZ.mul a2 c1))))
                   (DZ.add (DZ.mul a1 (DZ.mul b2 c3)) (DZ.add (DZ.mul a2 (DZ.mul b3 c1)) (DZ.mul a3 (DZ.mul b1 c2)))) :=
    DZ.eq_trans (DZ.add_congr (dz_mul_left_comm b1 a3 c2)
      (DZ.add_congr (dz_mul_left_comm b2 a1 c3) (dz_mul_left_comm b3 a2 c1)))
      (DZ.eq_trans (DZ.add_comm _ _) (DZ.add_assoc _ _ _))
  exact DZ.eq_trans hL (DZ.eq_trans (DZ.add_congr hP1 (DZ.neg_congr hP2)) (DZ.eq_symm hR))

/-- General non-degenerate `S3` orbit determinant formula:
    for `r1 = (a, b, c)`, `r2 = (b, a, c)`, `r3 = (c, a, b)` (matching `[(2,1,4), (1,2,4), (4,2,1)]`),
    `det3 = (a - b) * (b - c) * (a + b + c)`. -/
theorem det3_triadic_orbit (a b c : DZ) :
    DZ.eq (det3DZ (a, b, c) (b, a, c) (c, a, b))
          (DZ.mul (DZ.mul (DZ.sub a b) (DZ.sub b c)) (DZ.add (DZ.add a b) c)) := by
  -- Expand LHS = a*(a*b - c*a) - b*(b*b - c*c) + c*(b*a - a*c)
  --            = a*a*b - a*a*c - b*b*b + b*c*c + a*b*c - a*c*c
  let t_aab := DZ.mul (DZ.mul a a) b
  let t_aac := DZ.mul (DZ.mul a a) c
  let t_bbb := DZ.mul (DZ.mul b b) b
  let t_bcc := DZ.mul b (DZ.mul c c)
  let t_abc := DZ.mul (DZ.mul a b) c
  let t_acc := DZ.mul a (DZ.mul c c)
  let target := DZ.add (DZ.add t_aab (DZ.add t_bcc t_abc))
                       (DZ.neg (DZ.add t_aac (DZ.add t_bbb t_acc)))
  have hLHS : DZ.eq (det3DZ (a, b, c) (b, a, c) (c, a, b)) target := by
    have e1 : DZ.eq (DZ.mul a (DZ.sub (DZ.mul a b) (DZ.mul c a))) (DZ.add t_aab (DZ.neg t_aac)) :=
      DZ.eq_trans (DZ.mul_sub a _ _)
        (DZ.add_congr (DZ.eq_symm (DZ.mul_assoc a a b))
          (DZ.neg_congr (DZ.eq_trans (DZ.mul_congr_right a (DZ.mul_comm c a)) (DZ.eq_symm (DZ.mul_assoc a a c)))))
    have e2 : DZ.eq (DZ.neg (DZ.mul b (DZ.sub (DZ.mul b b) (DZ.mul c c)))) (DZ.add t_bcc (DZ.neg t_bbb)) :=
      DZ.eq_trans (DZ.neg_congr (DZ.mul_sub b _ _))
        (DZ.eq_trans (dz_neg_sub _ _) (DZ.add_congr (DZ.eq_refl _) (DZ.neg_congr (DZ.eq_symm (DZ.mul_assoc b b b)))))
    have e3 : DZ.eq (DZ.mul c (DZ.sub (DZ.mul b a) (DZ.mul a c))) (DZ.add t_abc (DZ.neg t_acc)) :=
      DZ.eq_trans (DZ.mul_sub c _ _)
        (DZ.add_congr
          (DZ.eq_trans (DZ.mul_comm c (DZ.mul b a)) (DZ.mul_congr_left c (DZ.mul_comm b a)))
          (DZ.neg_congr (DZ.eq_trans (dz_mul_left_comm c a c) (DZ.eq_refl _))))
    have h12 := DZ.eq_trans (DZ.add_congr e1 e2) (dz_add_add_add_comm _ _ _ _)
    have h123 := DZ.eq_trans (DZ.add_congr h12 e3) (dz_add_add_add_comm _ _ _ _)
    exact DZ.eq_trans h123
      (DZ.add_congr (DZ.add_assoc t_aab t_bcc t_abc)
        (DZ.eq_trans (DZ.add_assoc _ _ _)
          (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.eq_symm (dz_neg_add_eq t_bbb t_acc)))
            (DZ.eq_symm (dz_neg_add_eq t_aac (DZ.add t_bbb t_acc))))))
  have hRHS : DZ.eq (DZ.mul (DZ.mul (DZ.sub a b) (DZ.sub b c)) (DZ.add (DZ.add a b) c)) target := by
    -- (a - b) * (b - c) = (a*b + b*c) - (a*c + b*b)
    have hP : DZ.eq (DZ.mul (DZ.sub a b) (DZ.sub b c))
                    (DZ.sub (DZ.add (DZ.mul a b) (DZ.mul b c)) (DZ.add (DZ.mul a c) (DZ.mul b b))) := by
      have s1 := DZ.sub_mul a b (DZ.sub b c)
      have s2 := DZ.add_congr (DZ.mul_sub a b c) (DZ.eq_trans (DZ.neg_congr (DZ.mul_sub b b c)) (dz_neg_sub _ _))
      have s3 := dz_add_add_add_comm (DZ.mul a b) (DZ.neg (DZ.mul a c)) (DZ.mul b c) (DZ.neg (DZ.mul b b))
      exact DZ.eq_trans s1 (DZ.eq_trans s2 (DZ.eq_trans s3 (DZ.add_congr (DZ.eq_refl _) (DZ.eq_symm (dz_neg_add_eq _ _)))))
    -- Multiply by (a + b + c): cancel ab*b, ab*c vs ac*b, bc*b
    let ab := DZ.mul a b
    let bc := DZ.mul b c
    let ac := DZ.mul a c
    let bb := DZ.mul b b
    let S := DZ.add (DZ.add a b) c
    have hmul_sum (x : DZ) : DZ.eq (DZ.mul x S) (DZ.add (DZ.add (DZ.mul x a) (DZ.mul x b)) (DZ.mul x c)) :=
      DZ.eq_trans (DZ.mul_add x (DZ.add a b) c) (DZ.add_congr (DZ.mul_add x a b) (DZ.eq_refl _))
    have hpos : DZ.eq (DZ.mul (DZ.add ab bc) S)
        (DZ.add (DZ.add t_aab (DZ.add t_bcc t_abc))
                (DZ.add (DZ.mul a (DZ.mul b b)) (DZ.add (DZ.mul a (DZ.mul b c)) (DZ.mul (DZ.mul b b) c)))) := by
      have e1 := DZ.eq_trans (DZ.add_mul ab bc S) (DZ.add_congr (hmul_sum ab) (hmul_sum bc))
      have hab_a : DZ.eq (DZ.mul ab a) t_aab :=
        DZ.eq_trans (DZ.mul_assoc a b a) (DZ.eq_trans (DZ.mul_congr_right a (DZ.mul_comm b a)) (DZ.eq_symm (DZ.mul_assoc a a b)))
      have hab_b : DZ.eq (DZ.mul ab b) (DZ.mul a (DZ.mul b b)) := DZ.mul_assoc a b b
      have hbc_a : DZ.eq (DZ.mul bc a) (DZ.mul a (DZ.mul b c)) := DZ.mul_comm bc a
      have hbc_b : DZ.eq (DZ.mul bc b) (DZ.mul (DZ.mul b b) c) :=
        DZ.eq_trans (DZ.mul_assoc b c b) (DZ.eq_trans (DZ.mul_congr_right b (DZ.mul_comm c b)) (DZ.eq_symm (DZ.mul_assoc b b c)))
      have hbc_c : DZ.eq (DZ.mul bc c) t_bcc := DZ.mul_assoc b c c
      have e2 : DZ.eq (DZ.add (DZ.add (DZ.mul ab a) (DZ.mul ab b)) (DZ.mul ab c))
                      (DZ.add (DZ.add t_aab t_abc) (DZ.mul a (DZ.mul b b))) :=
        DZ.eq_trans (DZ.add_congr (DZ.add_congr hab_a hab_b) (DZ.eq_refl _))
          (DZ.eq_trans (DZ.add_assoc _ _ _)
            (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.add_comm _ _)) (DZ.eq_symm (DZ.add_assoc _ _ _))))
      have e3 : DZ.eq (DZ.add (DZ.add (DZ.mul bc a) (DZ.mul bc b)) (DZ.mul bc c))
                      (DZ.add t_bcc (DZ.add (DZ.mul a (DZ.mul b c)) (DZ.mul (DZ.mul b b) c))) :=
        DZ.eq_trans (DZ.add_congr (DZ.add_congr hbc_a hbc_b) hbc_c) (DZ.add_comm _ _)
      exact DZ.eq_trans e1
        (DZ.eq_trans (DZ.add_congr e2 e3)
          (DZ.eq_trans (dz_add_add_add_comm (DZ.add t_aab t_abc) (DZ.mul a (DZ.mul b b))
                                           t_bcc (DZ.add (DZ.mul a (DZ.mul b c)) (DZ.mul (DZ.mul b b) c)))
            (DZ.add_congr
              (DZ.eq_trans (DZ.add_assoc t_aab t_abc t_bcc) (DZ.add_congr (DZ.eq_refl _) (DZ.add_comm t_abc t_bcc)))
              (DZ.eq_refl _))))
    have hneg : DZ.eq (DZ.mul (DZ.add ac bb) S)
        (DZ.add (DZ.add t_aac (DZ.add t_bbb t_acc))
                (DZ.add (DZ.mul a (DZ.mul b b)) (DZ.add (DZ.mul a (DZ.mul b c)) (DZ.mul (DZ.mul b b) c)))) := by
      have e1 := DZ.eq_trans (DZ.add_mul ac bb S) (DZ.add_congr (hmul_sum ac) (hmul_sum bb))
      have hac_a : DZ.eq (DZ.mul ac a) t_aac :=
        DZ.eq_trans (DZ.mul_assoc a c a) (DZ.eq_trans (DZ.mul_congr_right a (DZ.mul_comm c a)) (DZ.eq_symm (DZ.mul_assoc a a c)))
      have hac_b : DZ.eq (DZ.mul ac b) (DZ.mul a (DZ.mul b c)) :=
        DZ.eq_trans (DZ.mul_assoc a c b) (DZ.mul_congr_right a (DZ.mul_comm c b))
      have hac_c : DZ.eq (DZ.mul ac c) t_acc := DZ.mul_assoc a c c
      have hbb_a : DZ.eq (DZ.mul bb a) (DZ.mul a (DZ.mul b b)) := DZ.mul_comm bb a
      have e2 : DZ.eq (DZ.add (DZ.add (DZ.mul ac a) (DZ.mul ac b)) (DZ.mul ac c))
                      (DZ.add (DZ.add t_aac t_acc) (DZ.mul a (DZ.mul b c))) :=
        DZ.eq_trans (DZ.add_congr (DZ.add_congr hac_a hac_b) hac_c)
          (DZ.eq_trans (DZ.add_assoc _ _ _)
            (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.add_comm _ _)) (DZ.eq_symm (DZ.add_assoc _ _ _))))
      have e3 : DZ.eq (DZ.add (DZ.add (DZ.mul bb a) (DZ.mul bb b)) (DZ.mul bb c))
                      (DZ.add t_bbb (DZ.add (DZ.mul a (DZ.mul b b)) (DZ.mul (DZ.mul b b) c))) :=
        DZ.eq_trans (DZ.add_congr (DZ.add_congr hbb_a (DZ.eq_refl _)) (DZ.eq_refl _))
          (DZ.eq_trans (DZ.add_congr (DZ.add_comm _ _) (DZ.eq_refl _)) (DZ.add_assoc _ _ _))
      exact DZ.eq_trans e1
        (DZ.eq_trans (DZ.add_congr e2 e3)
          (DZ.eq_trans (dz_add_add_add_comm (DZ.add t_aac t_acc) (DZ.mul a (DZ.mul b c))
                                           t_bbb (DZ.add (DZ.mul a (DZ.mul b b)) (DZ.mul (DZ.mul b b) c)))
            (DZ.add_congr
              (DZ.eq_trans (DZ.add_assoc t_aac t_acc t_bbb) (DZ.add_congr (DZ.eq_refl _) (DZ.add_comm t_acc t_bbb)))
              (dz_add_left_comm (DZ.mul a (DZ.mul b c)) (DZ.mul a (DZ.mul b b)) (DZ.mul (DZ.mul b b) c)))))
    -- Cancel common sum `K` in `(P + K) - (N + K) = P - N`
    let K := DZ.add (DZ.mul a (DZ.mul b b)) (DZ.add (DZ.mul a (DZ.mul b c)) (DZ.mul (DZ.mul b b) c))
    have hsubK (P N : DZ) : DZ.eq (DZ.sub (DZ.add P K) (DZ.add N K)) (DZ.sub P N) :=
      DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (dz_neg_add_eq N K))
        (DZ.eq_trans (dz_add_add_add_comm P K (DZ.neg N) (DZ.neg K))
          (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.add_neg_self K)) (DZ.add_zero _)))
    exact DZ.eq_trans (DZ.mul_congr_left S hP)
      (DZ.eq_trans (DZ.sub_mul (DZ.add ab bc) (DZ.add ac bb) S)
        (DZ.eq_trans (DZ.sub_congr hpos hneg) (hsubK _ _)))
  exact DZ.eq_trans hLHS (DZ.eq_symm hRHS)

/-- Concrete `S3` parity witnesses for `[2, 1, 4]` (row sum `7`): `-21` and chiral mirror `+21`. -/
theorem det3_214_eq_neg21 :
    DZ.eq (det3DZ (DZ.ofNat 2, DZ.ofNat 1, DZ.ofNat 4)
                  (DZ.ofNat 1, DZ.ofNat 2, DZ.ofNat 4)
                  (DZ.ofNat 4, DZ.ofNat 2, DZ.ofNat 1))
          (DZ.neg (DZ.ofNat 21)) := rfl

theorem det3_214_swap_eq_pos21 :
    DZ.eq (det3DZ (DZ.ofNat 1, DZ.ofNat 2, DZ.ofNat 4)
                  (DZ.ofNat 2, DZ.ofNat 1, DZ.ofNat 4)
                  (DZ.ofNat 4, DZ.ofNat 2, DZ.ofNat 1))
          (DZ.ofNat 21) := rfl

/-- Negative controls: repeated entries (`[2,2,4]`) or zero row sum (`[1,2,-3]`) collapse `det3` to `0`. -/
theorem det3_repeated_collapses :
    DZ.eq (det3DZ (DZ.ofNat 2, DZ.ofNat 2, DZ.ofNat 4)
                  (DZ.ofNat 2, DZ.ofNat 2, DZ.ofNat 4)
                  (DZ.ofNat 4, DZ.ofNat 2, DZ.ofNat 2)) DZ.zero := rfl

theorem det3_zero_sum_collapses :
    DZ.eq (det3DZ (DZ.ofNat 1, DZ.ofNat 2, DZ.neg (DZ.ofNat 3))
                  (DZ.ofNat 2, DZ.ofNat 1, DZ.neg (DZ.ofNat 3))
                  (DZ.neg (DZ.ofNat 3), DZ.ofNat 1, DZ.ofNat 2)) DZ.zero := rfl

/-! ## Section 3: Universal Tri-Partition Optimality on `Omega_m = {1, ..., 6m + 3}` (ALL `m : Nat`) -/

/-- Pure subtraction-free absolute distance on `Nat` (zero overlapping wildcards -> zero `propext`). -/
def distNat : Nat → Nat → Nat
  | 0,     y     => y
  | x + 1, 0     => x + 1
  | x + 1, y + 1 => distNat x y

theorem distNat_add_left : ∀ (x k : Nat), distNat x (x + k) = k
  | 0,     k => nat_zero_add k
  | x + 1, k => by
    change distNat (x + 1) ((x + 1) + k) = k
    rw [nat_succ_add x k]
    exact distNat_add_left x k

theorem distNat_add_right : ∀ (y k : Nat), distNat (y + k) y = k
  | 0,     k => by
    change distNat (0 + k) 0 = k
    rw [nat_zero_add k]
    cases k with
    | zero => rfl
    | succ j => rfl
  | y + 1, k => by
    change distNat ((y + 1) + k) (y + 1) = k
    rw [nat_succ_add y k]
    exact distNat_add_right y k

/-- Sum of `distNat (3*j + c) p` over `j = 0, ..., n`. -/
def sumClassAux (c p : Nat) : Nat → Nat
  | 0     => distNat c p
  | n + 1 => sumClassAux c p n + distNat (3 * (n + 1) + c) p

/-- Exact distance sum from pivot `p` to residue class `C_c` (`c ∈ {1, 2, 3}`) inside
    `Omega_m = {1, ..., 6m + 3}` (each class has `2m + 1` elements: `j = 0, ..., 2m`). -/
def classSum (m c p : Nat) : Nat := sumClassAux c p (2 * m)

/-- Tail sum of `distNat (3*(q + 1 + i) + c) p` over `i = 0, ..., t - 1` (`t` terms). -/
def sumTail (c p q : Nat) : Nat → Nat
  | 0     => 0
  | t + 1 => sumTail c p q t + distNat (3 * (q + 1 + t) + c) p

theorem sumClassAux_split (c p q : Nat) :
    ∀ t : Nat, sumClassAux c p (q + t) = sumClassAux c p q + sumTail c p q t
  | 0     => rfl
  | t + 1 => by
    change sumClassAux c p (q + t) + distNat (3 * (q + t + 1) + c) p =
           sumClassAux c p q + (sumTail c p q t + distNat (3 * (q + 1 + t) + c) p)
    rw [sumClassAux_split c p q t, nat_add_assoc]
    have hq : q + t + 1 = q + 1 + t := (nat_add_right_comm q 1 t).symm
    rw [hq]

/-- Lower sum for `c <= r` (`r = c + d`): `sumClassAux c (3*q + c + d) q = 3 * tri q + d * (q + 1)`. -/
private theorem sumLower_le (c d : Nat) :
    ∀ q : Nat, sumClassAux c (3 * q + (c + d)) q = 3 * tri q + d * (q + 1)
  | 0     => by
    change distNat c (0 + (c + d)) = 0 + (0 + d)
    rw [nat_zero_add, nat_zero_add, nat_zero_add]
    exact distNat_add_left c d
  | q + 1 => by
    -- Re-index: every term `j <= q` increases its distance to the pivot by exactly `3`!
    have hshift_all : ∀ (n : Nat), NatLe n q →
        sumClassAux c (3 * (q + 1) + (c + d)) n =
        sumClassAux c (3 * q + (c + d)) n + 3 * (n + 1) := by
      intro n hnq
      induction n with
      | zero =>
        change distNat c (3 * (q + 1) + (c + d)) = distNat c (3 * q + (c + d)) + 3
        have e1 : 3 * (q + 1) + (c + d) = c + (3 * q + d + 3) := by
          rw [nat_mul_succ 3 q, nat_add_right_comm (3 * q) 3 (c + d),
              ← nat_add_assoc (3 * q) c d, nat_add_comm (3 * q) c, nat_add_assoc c (3 * q) d,
              nat_add_assoc c (3 * q + d) 3]
        have e2 : 3 * q + (c + d) = c + (3 * q + d) := by
          rw [← nat_add_assoc (3 * q) c d, nat_add_comm (3 * q) c, nat_add_assoc]
        rw [e1, e2, distNat_add_left c (3 * q + d + 3), distNat_add_left c (3 * q + d)]
      | succ n ih =>
        have hle_n : NatLe n q := natLe_trans ⟨1, rfl⟩ hnq
        change sumClassAux c (3 * (q + 1) + (c + d)) n + distNat (3 * (n + 1) + c) (3 * (q + 1) + (c + d)) =
               (sumClassAux c (3 * q + (c + d)) n + distNat (3 * (n + 1) + c) (3 * q + (c + d))) + (3 * (n + 1) + 3)
        rw [ih hle_n]
        match hnq with
        | ⟨k, hk⟩ =>
          have e_piv1 : 3 * (q + 1) + (c + d) = (3 * (n + 1) + c) + (3 * k + d + 3) := by
            rw [← hk, nat_mul_succ 3 (n + 1 + k), nat_mul_add 3 (n + 1) k]
            rw [nat_add_right_comm (3 * (n + 1) + 3 * k) 3 (c + d)]
            rw [nat_add_assoc (3 * (n + 1)) (3 * k) (c + d), nat_add_left_comm (3 * k) c d]
            rw [← nat_add_assoc (3 * (n + 1)) c (3 * k + d), nat_add_assoc (3 * (n + 1) + c) (3 * k + d) 3]
          have e_piv0 : 3 * q + (c + d) = (3 * (n + 1) + c) + (3 * k + d) := by
            rw [← hk, nat_mul_add 3 (n + 1) k, nat_add_assoc (3 * (n + 1)) (3 * k) (c + d),
                nat_add_left_comm (3 * k) c d, ← nat_add_assoc (3 * (n + 1)) c (3 * k + d)]
          rw [e_piv1, e_piv0, distNat_add_left _ (3 * k + d + 3), distNat_add_left _ (3 * k + d)]
          rw [nat_add_add_add_comm]
    change sumClassAux c (3 * (q + 1) + (c + d)) q + distNat (3 * (q + 1) + c) (3 * (q + 1) + (c + d)) =
           3 * (tri q + (q + 1)) + (d * (q + 1) + d)
    rw [hshift_all q (natLe_refl q), sumLower_le c d q]
    have hlast : distNat (3 * (q + 1) + c) (3 * (q + 1) + (c + d)) = d := by
      rw [← nat_add_assoc (3 * (q + 1)) c d]
      exact distNat_add_left (3 * (q + 1) + c) d
    rw [hlast, nat_mul_add 3 (tri q) (q + 1), nat_add_assoc (3 * tri q + d * (q + 1)) (3 * (q + 1)) d,
        nat_add_add_add_comm]

/-- Upper tail sum for `r = c + d` with `d + e = 3`:
    `sumTail c (3*q + c + d) q t + d * t = 3 * tri t`. -/
private theorem sumTail_le (c d e q : Nat) (hde : d + e = 3) :
    ∀ t : Nat, sumTail c (3 * q + (c + d)) q t + d * t = 3 * tri t
  | 0     => rfl
  | t + 1 => by
    change (sumTail c (3 * q + (c + d)) q t + distNat (3 * (q + 1 + t) + c) (3 * q + (c + d))) + (d * t + d) =
           3 * (tri t + (t + 1))
    have hdist : distNat (3 * (q + 1 + t) + c) (3 * q + (c + d)) = 3 * t + e := by
      have harg : 3 * (q + 1 + t) + c = (3 * q + (c + d)) + (3 * t + e) := by
        have h3 : 3 * q + 3 = 3 * q + (d + e) := congrArg (fun x => 3 * q + x) hde.symm
        rw [nat_mul_add 3 (q + 1) t, nat_mul_succ 3 q, h3]
        have h1 : (3 * q + (d + e)) + 3 * t + c = (3 * q + c) + (3 * t + (d + e)) := by
          rw [nat_add_assoc (3 * q) (d + e) (3 * t), nat_add_comm (d + e) (3 * t),
              nat_add_right_comm (3 * q) (3 * t + (d + e)) c]
        have h2 : (3 * q + (c + d)) + (3 * t + e) = (3 * q + c) + (3 * t + (d + e)) := by
          rw [← nat_add_assoc (3 * q) c d, nat_add_assoc (3 * q + c) d (3 * t + e),
              nat_add_left_comm d (3 * t) e]
        exact Eq.trans h1 h2.symm
      rw [harg]
      exact distNat_add_right _ _
    rw [hdist, nat_add_add_add_comm, sumTail_le c d e q hde t]
    rw [nat_mul_add 3 (tri t) (t + 1), nat_mul_succ 3 t]
    rw [nat_add_assoc (3 * t) e d, nat_add_comm e d, hde]

/-- Lower sum for `c = r + d` with `d + e = 3`:
    `sumClassAux (r + d) (3*q + r) q + d * q = 3 * tri q + d`.
    Zero induction needed on step: `3*(q+1) + r = 3*q + ((r + d) + e)` reduces directly to `sumLower_le`! -/
private theorem sumLower_gt (r d e : Nat) (hde : d + e = 3) :
    ∀ q : Nat, sumClassAux (r + d) (3 * q + r) q + d * q = 3 * tri q + d
  | 0     => by
    change distNat (r + d) (0 + r) + 0 = 0 + d
    rw [nat_zero_add, nat_zero_add, nat_add_zero]
    exact distNat_add_right r d
  | q + 1 => by
    have hpiv : 3 * (q + 1) + r = 3 * q + ((r + d) + e) := by
      have h3 : 3 * q + 3 = 3 * q + (d + e) := congrArg (fun x => 3 * q + x) hde.symm
      rw [nat_mul_succ 3 q, h3, nat_add_right_comm (3 * q) (d + e) r,
          nat_add_assoc (3 * q) r (d + e), ← nat_add_assoc r d e]
    change (sumClassAux (r + d) (3 * (q + 1) + r) q +
            distNat (3 * (q + 1) + (r + d)) (3 * (q + 1) + r)) + d * (q + 1) =
           3 * (tri q + (q + 1)) + d
    have hlow : sumClassAux (r + d) (3 * (q + 1) + r) q = 3 * tri q + e * (q + 1) := by
      rw [hpiv]
      exact sumLower_le (r + d) e q
    have hlast : distNat (3 * (q + 1) + (r + d)) (3 * (q + 1) + r) = d := by
      rw [← nat_add_assoc (3 * (q + 1)) r d]
      exact distNat_add_right (3 * (q + 1) + r) d
    rw [hlow, hlast, nat_add_right_comm (3 * tri q + e * (q + 1)) d (d * (q + 1))]
    rw [nat_add_assoc (3 * tri q) (e * (q + 1)) (d * (q + 1))]
    rw [← nat_add_mul e d (q + 1), nat_add_comm e d, hde, nat_mul_add 3 (tri q) (q + 1)]

/-- Upper tail sum for `c = r + d`: `sumTail (r + d) (3*q + r) q t = 3 * tri t + d * t`. -/
private theorem sumTail_gt (r d q : Nat) :
    ∀ t : Nat, sumTail (r + d) (3 * q + r) q t = 3 * tri t + d * t
  | 0     => rfl
  | t + 1 => by
    change sumTail (r + d) (3 * q + r) q t + distNat (3 * (q + 1 + t) + (r + d)) (3 * q + r) =
           3 * (tri t + (t + 1)) + (d * t + d)
    have hdist : distNat (3 * (q + 1 + t) + (r + d)) (3 * q + r) = 3 * (t + 1) + d := by
      have harg : 3 * (q + 1 + t) + (r + d) = (3 * q + r) + (3 * (t + 1) + d) := by
        have hq : q + 1 + t = q + (t + 1) := by rw [nat_add_assoc q 1 t, nat_add_comm 1 t]
        rw [hq, nat_mul_add 3 q (t + 1), ← nat_add_assoc (3 * q + 3 * (t + 1)) r d]
        rw [nat_add_right_comm (3 * q) (3 * (t + 1)) r, nat_add_assoc (3 * q + r) (3 * (t + 1)) d]
      rw [harg]
      exact distNat_add_right _ _
    rw [sumTail_gt r d q t, hdist, nat_mul_add 3 (tri t) (t + 1), nat_add_add_add_comm]

/-- Combined `Nat` identity when `r = c + d` (`d + e = 3`) and `q + t = 2*m`:
    `classSum m c (3*q + c + d) + d * t = (3 * tri q + 3 * tri t) + d * (q + 1)`. -/
theorem classSum_le_identity {m q t c d e : Nat} (hqt : q + t = 2 * m) (hde : d + e = 3) :
    classSum m c (3 * q + (c + d)) + d * t = (3 * tri q + 3 * tri t) + d * (q + 1) := by
  unfold classSum
  rw [← hqt, sumClassAux_split c (3 * q + (c + d)) q t]
  rw [nat_add_assoc, sumTail_le c d e q hde t, sumLower_le c d q]
  rw [nat_add_right_comm (3 * tri q) (d * (q + 1)) (3 * tri t)]

/-- Combined `Nat` identity when `c = r + d` (`d + e = 3`) and `q + t = 2*m`:
    `classSum m (r + d) (3*q + r) + d * q = (3 * tri q + 3 * tri t) + d * (t + 1)`. -/
theorem classSum_gt_identity {m q t r d e : Nat} (hqt : q + t = 2 * m) (hde : d + e = 3) :
    classSum m (r + d) (3 * q + r) + d * q = (3 * tri q + 3 * tri t) + d * (t + 1) := by
  unfold classSum
  rw [← hqt, sumClassAux_split (r + d) (3 * q + r) q t]
  rw [nat_add_right_comm, sumLower_gt r d e hde q, sumTail_gt r d q t]
  rw [nat_add_add_add_comm (3 * tri q) d (3 * tri t) (d * t), nat_add_comm d (d * t), nat_mul_succ d t]

/-- Integer balance variance `V(S1, S2, S3) = (S1 - S2)^2 + (S2 - S3)^2 + (S3 - S1)^2` in `DZ`. -/
def triVarianceDZ (s1 s2 s3 : DZ) : DZ :=
  let d12 := DZ.sub s1 s2
  let d23 := DZ.sub s2 s3
  let d31 := DZ.sub s3 s1
  DZ.add (DZ.add (DZ.mul d12 d12) (DZ.mul d23 d23)) (DZ.mul d31 d31)

def triVarianceAt (m p : Nat) : DZ :=
  triVarianceDZ (DZ.ofNat (classSum m 1 p)) (DZ.ofNat (classSum m 2 p)) (DZ.ofNat (classSum m 3 p))

private theorem dz_sub_eq_of_nat_add {a b c d : Nat} (h : a + b = c + d) :
    DZ.eq (DZ.sub (DZ.ofNat a) (DZ.ofNat c)) (DZ.sub (DZ.ofNat d) (DZ.ofNat b)) := by
  -- a - c = d - b  <=>  a + b = d + c
  show (a + 0) + (0 + b) = (d + 0) + (0 + c)
  rw [nat_add_zero, nat_add_zero, nat_zero_add, nat_zero_add, nat_add_comm d c]
  exact h

private theorem dz_sub_cancel_base (B x y : DZ) :
    DZ.eq (DZ.sub (DZ.add B x) (DZ.add B y)) (DZ.sub x y) :=
  DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (dz_neg_add_eq B y))
    (DZ.eq_trans (dz_add_add_add_comm B x (DZ.neg B) (DZ.neg y))
      (DZ.eq_trans (DZ.add_congr (DZ.add_neg_self B) (DZ.eq_refl _)) (DZ.zero_add _)))

private theorem dz_triVariance_shift {s1 s2 s3 B x1 x2 x3 : DZ}
    (h1 : DZ.eq (DZ.sub s1 B) x1) (h2 : DZ.eq (DZ.sub s2 B) x2) (h3 : DZ.eq (DZ.sub s3 B) x3) :
    DZ.eq (triVarianceDZ s1 s2 s3) (triVarianceDZ x1 x2 x3) := by
  have sub_shift (a b x y : DZ) (ha : DZ.eq (DZ.sub a B) x) (hb : DZ.eq (DZ.sub b B) y) :
      DZ.eq (DZ.sub a b) (DZ.sub x y) := by
    have ha' : DZ.eq a (DZ.add B x) :=
      DZ.eq_trans (DZ.eq_symm (DZ.add_zero a))
        (DZ.eq_trans (DZ.add_congr (DZ.eq_refl a) (DZ.eq_symm (DZ.neg_add_self B)))
          (DZ.eq_trans (DZ.eq_symm (DZ.add_assoc a (DZ.neg B) B))
            (DZ.eq_trans (DZ.add_comm (DZ.sub a B) B) (DZ.add_congr (DZ.eq_refl B) ha))))
    have hb' : DZ.eq b (DZ.add B y) :=
      DZ.eq_trans (DZ.eq_symm (DZ.add_zero b))
        (DZ.eq_trans (DZ.add_congr (DZ.eq_refl b) (DZ.eq_symm (DZ.neg_add_self B)))
          (DZ.eq_trans (DZ.eq_symm (DZ.add_assoc b (DZ.neg B) B))
            (DZ.eq_trans (DZ.add_comm (DZ.sub b B) B) (DZ.add_congr (DZ.eq_refl B) hb))))
    exact DZ.eq_trans (DZ.sub_congr ha' hb') (dz_sub_cancel_base B x y)
  have d12 := sub_shift s1 s2 x1 x2 h1 h2
  have d23 := sub_shift s2 s3 x2 x3 h2 h3
  have d31 := sub_shift s3 s1 x3 x1 h3 h1
  exact DZ.add_congr (DZ.add_congr (DZ.mul_congr d12 d12) (DZ.mul_congr d23 d23)) (DZ.mul_congr d31 d31)

/-- Algebraic identity for `r = 2` (`C2`):
    `triVarianceDZ (Δ + 1) 0 (1 - Δ) = 6 * Δ^2 + 2`. -/
private theorem dz_var_r2 (Δ : DZ) :
    DZ.eq (triVarianceDZ (DZ.add Δ DZ.one) DZ.zero (DZ.sub DZ.one Δ))
          (DZ.add (DZ.mul (DZ.ofNat 6) (DZ.mul Δ Δ)) (DZ.ofNat 2)) := by
  have d12 : DZ.eq (DZ.sub (DZ.add Δ DZ.one) DZ.zero) (DZ.add Δ DZ.one) :=
    DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) DZ.neg_zero) (DZ.add_zero _)
  have d23 : DZ.eq (DZ.sub DZ.zero (DZ.sub DZ.one Δ)) (DZ.sub Δ DZ.one) :=
    DZ.eq_trans (DZ.zero_add _) (dz_neg_sub DZ.one Δ)
  have d31 : DZ.eq (DZ.sub (DZ.sub DZ.one Δ) (DZ.add Δ DZ.one)) (DZ.neg (DZ.mul (DZ.ofNat 2) Δ)) := by
    have h1 : DZ.eq (DZ.sub (DZ.sub DZ.one Δ) (DZ.add Δ DZ.one))
                    (DZ.add (DZ.add DZ.one (DZ.neg DZ.one)) (DZ.add (DZ.neg Δ) (DZ.neg Δ))) :=
      DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (dz_neg_add_eq Δ DZ.one))
        (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.add_comm (DZ.neg Δ) (DZ.neg DZ.one)))
          (dz_add_add_add_comm DZ.one (DZ.neg Δ) (DZ.neg DZ.one) (DZ.neg Δ)))
    have h2 : DZ.eq (DZ.add (DZ.neg Δ) (DZ.neg Δ)) (DZ.neg (DZ.mul (DZ.ofNat 2) Δ)) :=
      DZ.eq_trans (DZ.eq_symm (dz_neg_add_eq Δ Δ))
        (DZ.neg_congr (DZ.eq_symm (DZ.eq_trans (DZ.mul_congr_left Δ (dz_ofNat_add_eq 1 1))
          (DZ.eq_trans (DZ.add_mul DZ.one DZ.one Δ) (DZ.add_congr (DZ.one_mul Δ) (DZ.one_mul Δ))))))
    exact DZ.eq_trans h1 (DZ.eq_trans (DZ.add_congr (DZ.add_neg_self DZ.one) h2) (DZ.zero_add _))
  -- (Δ + 1)^2 + (Δ - 1)^2 = 2*Δ^2 + 2
  have hsq1 : DZ.eq (DZ.mul (DZ.add Δ DZ.one) (DZ.add Δ DZ.one))
                    (DZ.add (DZ.add (DZ.mul Δ Δ) DZ.one) (DZ.add Δ Δ)) :=
    DZ.eq_trans (DZ.add_mul Δ DZ.one (DZ.add Δ DZ.one))
      (DZ.eq_trans (DZ.add_congr (DZ.eq_trans (DZ.mul_add Δ Δ DZ.one) (DZ.add_congr (DZ.eq_refl _) (DZ.mul_one Δ)))
                                 (DZ.one_mul (DZ.add Δ DZ.one)))
        (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.add_comm Δ DZ.one))
          (dz_add_add_add_comm (DZ.mul Δ Δ) Δ DZ.one Δ)))
  have hsq2 : DZ.eq (DZ.mul (DZ.sub Δ DZ.one) (DZ.sub Δ DZ.one))
                    (DZ.add (DZ.add (DZ.mul Δ Δ) DZ.one) (DZ.neg (DZ.add Δ Δ))) := by
    have e1 := DZ.add_mul Δ (DZ.neg DZ.one) (DZ.sub Δ DZ.one)
    have e2 : DZ.eq (DZ.mul Δ (DZ.sub Δ DZ.one)) (DZ.add (DZ.mul Δ Δ) (DZ.neg Δ)) :=
      DZ.eq_trans (DZ.mul_sub Δ Δ DZ.one) (DZ.add_congr (DZ.eq_refl _) (DZ.neg_congr (DZ.mul_one Δ)))
    have e3 : DZ.eq (DZ.mul (DZ.neg DZ.one) (DZ.sub Δ DZ.one)) (DZ.add (DZ.neg Δ) DZ.one) :=
      DZ.eq_trans (DZ.neg_mul DZ.one (DZ.sub Δ DZ.one))
        (DZ.eq_trans (DZ.neg_congr (DZ.one_mul _)) (DZ.eq_trans (dz_neg_sub Δ DZ.one) (DZ.add_comm DZ.one (DZ.neg Δ))))
    exact DZ.eq_trans e1
      (DZ.eq_trans (DZ.add_congr e2 e3)
        (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.add_comm (DZ.neg Δ) DZ.one))
          (DZ.eq_trans (dz_add_add_add_comm (DZ.mul Δ Δ) (DZ.neg Δ) DZ.one (DZ.neg Δ))
            (DZ.add_congr (DZ.eq_refl _) (DZ.eq_symm (dz_neg_add_eq Δ Δ))))))
  have h12_sum : DZ.eq (DZ.add (DZ.mul (DZ.add Δ DZ.one) (DZ.add Δ DZ.one))
                               (DZ.mul (DZ.sub Δ DZ.one) (DZ.sub Δ DZ.one)))
                       (DZ.add (DZ.mul (DZ.ofNat 2) (DZ.mul Δ Δ)) (DZ.ofNat 2)) := by
    have s1 := DZ.eq_trans (DZ.add_congr hsq1 hsq2)
      (dz_add_add_add_comm (DZ.add (DZ.mul Δ Δ) DZ.one) (DZ.add Δ Δ)
                           (DZ.add (DZ.mul Δ Δ) DZ.one) (DZ.neg (DZ.add Δ Δ)))
    have s2 := DZ.eq_trans s1
      (DZ.eq_trans (DZ.add_congr (dz_add_add_add_comm (DZ.mul Δ Δ) DZ.one (DZ.mul Δ Δ) DZ.one) (DZ.add_neg_self _))
        (DZ.add_zero _))
    have h2x (x : DZ) : DZ.eq (DZ.add x x) (DZ.mul (DZ.ofNat 2) x) :=
      DZ.eq_symm (DZ.eq_trans (DZ.mul_congr_left x (dz_ofNat_add_eq 1 1))
        (DZ.eq_trans (DZ.add_mul DZ.one DZ.one x) (DZ.add_congr (DZ.one_mul x) (DZ.one_mul x))))
    exact DZ.eq_trans s2 (DZ.add_congr (h2x (DZ.mul Δ Δ)) (DZ.eq_symm (dz_ofNat_add_eq 1 1)))
  have hsq3 : DZ.eq (DZ.mul (DZ.neg (DZ.mul (DZ.ofNat 2) Δ)) (DZ.neg (DZ.mul (DZ.ofNat 2) Δ)))
                    (DZ.mul (DZ.ofNat 4) (DZ.mul Δ Δ)) :=
    DZ.eq_trans (dz_neg_mul_neg _ _)
      (DZ.eq_trans (DZ.mul_assoc (DZ.ofNat 2) Δ (DZ.mul (DZ.ofNat 2) Δ))
        (DZ.eq_trans (DZ.mul_congr_right _ (dz_mul_left_comm Δ (DZ.ofNat 2) Δ))
          (DZ.eq_trans (DZ.eq_symm (DZ.mul_assoc (DZ.ofNat 2) (DZ.ofNat 2) (DZ.mul Δ Δ)))
            (DZ.mul_congr_left _ (DZ.eq_symm (DZ.ofNat_mul 2 2))))))
  have htot := DZ.add_congr
    (DZ.eq_trans (DZ.add_congr (DZ.mul_congr d12 d12) (DZ.mul_congr d23 d23)) h12_sum)
    (DZ.eq_trans (DZ.mul_congr d31 d31) hsq3)
  -- (2*Δ^2 + 2) + 4*Δ^2 = 6*Δ^2 + 2
  have hfin : DZ.eq (DZ.add (DZ.add (DZ.mul (DZ.ofNat 2) (DZ.mul Δ Δ)) (DZ.ofNat 2))
                            (DZ.mul (DZ.ofNat 4) (DZ.mul Δ Δ)))
                    (DZ.add (DZ.mul (DZ.ofNat 6) (DZ.mul Δ Δ)) (DZ.ofNat 2)) :=
    DZ.eq_trans (DZ.add_assoc _ _ _)
      (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.add_comm _ _))
        (DZ.eq_trans (DZ.eq_symm (DZ.add_assoc _ _ _))
          (DZ.add_congr
            (DZ.eq_trans (DZ.eq_symm (DZ.add_mul (DZ.ofNat 2) (DZ.ofNat 4) (DZ.mul Δ Δ)))
              (DZ.mul_congr_left _ (DZ.eq_symm (dz_ofNat_add_eq 2 4))))
            (DZ.eq_refl _))))
  exact DZ.eq_trans htot hfin

/-- Algebraic identity for `r = 1` (`0, w, 2*w`) and `r = 3` (`2*w, w, 0`):
    `triVarianceDZ = 6 * w^2`. -/
private theorem dz_var_arith_prog (w : DZ) :
    DZ.eq (triVarianceDZ DZ.zero w (DZ.mul (DZ.ofNat 2) w))
          (DZ.mul (DZ.ofNat 6) (DZ.mul w w)) ∧
    DZ.eq (triVarianceDZ (DZ.mul (DZ.ofNat 2) w) w DZ.zero)
          (DZ.mul (DZ.ofNat 6) (DZ.mul w w)) := by
  have h2w_sub_w : DZ.eq (DZ.sub (DZ.mul (DZ.ofNat 2) w) w) w :=
    DZ.eq_trans (DZ.sub_congr
      (DZ.eq_trans (DZ.mul_congr_left w (dz_ofNat_add_eq 1 1))
        (DZ.eq_trans (DZ.add_mul DZ.one DZ.one w) (DZ.add_congr (DZ.one_mul w) (DZ.one_mul w))))
      (DZ.eq_refl w))
      (DZ.eq_trans (DZ.add_assoc w w (DZ.neg w))
        (DZ.eq_trans (DZ.add_congr (DZ.eq_refl w) (DZ.add_neg_self w)) (DZ.add_zero w)))
  have h2w_sq : DZ.eq (DZ.mul (DZ.mul (DZ.ofNat 2) w) (DZ.mul (DZ.ofNat 2) w))
                      (DZ.mul (DZ.ofNat 4) (DZ.mul w w)) :=
    DZ.eq_trans (DZ.mul_assoc (DZ.ofNat 2) w (DZ.mul (DZ.ofNat 2) w))
      (DZ.eq_trans (DZ.mul_congr_right _ (dz_mul_left_comm w (DZ.ofNat 2) w))
        (DZ.eq_trans (DZ.eq_symm (DZ.mul_assoc (DZ.ofNat 2) (DZ.ofNat 2) (DZ.mul w w)))
          (DZ.mul_congr_left _ (DZ.eq_symm (DZ.ofNat_mul 2 2)))))
  have hsum6 : DZ.eq (DZ.add (DZ.add (DZ.mul w w) (DZ.mul w w)) (DZ.mul (DZ.ofNat 4) (DZ.mul w w)))
                     (DZ.mul (DZ.ofNat 6) (DZ.mul w w)) := by
    have h2 : DZ.eq (DZ.add (DZ.mul w w) (DZ.mul w w)) (DZ.mul (DZ.ofNat 2) (DZ.mul w w)) :=
      DZ.eq_symm (DZ.eq_trans (DZ.mul_congr_left _ (dz_ofNat_add_eq 1 1))
        (DZ.eq_trans (DZ.add_mul DZ.one DZ.one _) (DZ.add_congr (DZ.one_mul _) (DZ.one_mul _))))
    exact DZ.eq_trans (DZ.add_congr h2 (DZ.eq_refl _))
      (DZ.eq_trans (DZ.eq_symm (DZ.add_mul (DZ.ofNat 2) (DZ.ofNat 4) (DZ.mul w w)))
        (DZ.mul_congr_left _ (DZ.eq_symm (dz_ofNat_add_eq 2 4))))
  constructor
  · have d12 : DZ.eq (DZ.sub DZ.zero w) (DZ.neg w) := DZ.zero_add (DZ.neg w)
    have d23 : DZ.eq (DZ.sub w (DZ.mul (DZ.ofNat 2) w)) (DZ.neg w) :=
      DZ.eq_trans (DZ.eq_symm (dz_neg_sub (DZ.mul (DZ.ofNat 2) w) w)) (DZ.neg_congr h2w_sub_w)
    have d31 : DZ.eq (DZ.sub (DZ.mul (DZ.ofNat 2) w) DZ.zero) (DZ.mul (DZ.ofNat 2) w) :=
      DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) DZ.neg_zero) (DZ.add_zero _)
    exact DZ.eq_trans
      (DZ.add_congr
        (DZ.add_congr (DZ.eq_trans (DZ.mul_congr d12 d12) (dz_neg_mul_neg w w))
                      (DZ.eq_trans (DZ.mul_congr d23 d23) (dz_neg_mul_neg w w)))
        (DZ.eq_trans (DZ.mul_congr d31 d31) h2w_sq))
      hsum6
  · have d12 : DZ.eq (DZ.sub (DZ.mul (DZ.ofNat 2) w) w) w := h2w_sub_w
    have d23 : DZ.eq (DZ.sub w DZ.zero) w :=
      DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) DZ.neg_zero) (DZ.add_zero w)
    have d31 : DZ.eq (DZ.sub DZ.zero (DZ.mul (DZ.ofNat 2) w)) (DZ.neg (DZ.mul (DZ.ofNat 2) w)) :=
      DZ.zero_add _
    exact DZ.eq_trans
      (DZ.add_congr
        (DZ.add_congr (DZ.mul_congr d12 d12) (DZ.mul_congr d23 d23))
        (DZ.eq_trans (DZ.mul_congr d31 d31) (DZ.eq_trans (dz_neg_mul_neg _ _) h2w_sq)))
      hsum6

/-- Any non-zero `DZ` has square `>= 1`. -/
private theorem dz_sq_ge_one {x : DZ} (hne : ¬ DZ.eq x DZ.zero) : DZ.le DZ.one (DZ.mul x x) := by
  have hpos : DZ.pos (DZ.mul x x) := DZ.sq_pos_of_ne_zero hne
  match hpos with
  | ⟨k, hk⟩ =>
    refine ⟨k, ?_⟩
    change (1 + (DZ.mul x x).m) + k = (DZ.mul x x).p + 0
    rw [nat_add_zero, nat_add_comm 1 (DZ.mul x x).m, nat_add_assoc, nat_add_comm 1 k]
    exact hk

private theorem nat_eq_of_dz_sub_zero {a b : Nat}
    (h : DZ.eq (DZ.sub (DZ.ofNat a) (DZ.ofNat b)) DZ.zero) : a = b := by
  have h1 : a = 0 + (0 + b) := h
  rw [nat_zero_add, nat_zero_add] at h1
  exact h1

/-- When `q + t = 2 * m`, `Δ = q - t` is even, so `1 - Δ ≠ 0` and `1 + Δ ≠ 0`! -/
private theorem dz_odd_ne_zero_of_even_sum {m q t : Nat} (hqt : q + t = 2 * m) :
    ¬ DZ.eq (DZ.sub (DZ.ofNat (t + 1)) (DZ.ofNat q)) DZ.zero ∧
    ¬ DZ.eq (DZ.sub (DZ.ofNat (q + 1)) (DZ.ofNat t)) DZ.zero := by
  have heven_ne_odd : ∀ a b : Nat, a + a ≠ (b + b) + 1 := by
    intro a
    induction a with
    | zero => intro b h; exact nat_zero_ne_succ _ h
    | succ a ih =>
      intro b h
      cases b with
      | zero =>
        have h' : (a + a) + 2 = 1 := Eq.trans (nat_add_add_add_comm a 1 a 1).symm h
        exact nat_succ_ne_zero (a + a) (nat_succ_inj h')
      | succ b =>
        have hL : (a + 1) + (a + 1) = (a + a) + 2 := nat_add_add_add_comm a 1 a 1
        have hR : ((b + 1) + (b + 1)) + 1 = ((b + b) + 1) + 2 := by
          rw [nat_add_add_add_comm b 1 b 1, nat_add_right_comm (b + b) 2 1]
        exact ih b (nat_succ_inj (nat_succ_inj (Eq.trans hL.symm (Eq.trans h hR))))
  have h2m : 2 * m = m + m := by rw [nat_succ_mul 1 m, nat_one_mul m]
  constructor
  · intro h0
    have heq : t + 1 = q := nat_eq_of_dz_sub_zero h0
    have hbad : m + m = (t + t) + 1 := by
      rw [← h2m, ← hqt, ← heq, nat_add_comm (t + 1) t, nat_add_assoc t t 1]
    exact heven_ne_odd m t hbad
  · intro h0
    have heq : q + 1 = t := nat_eq_of_dz_sub_zero h0
    have hbad : m + m = (q + q) + 1 := by
      rw [← h2m, ← hqt, ← heq, nat_add_assoc q q 1]
    exact heven_ne_odd m q hbad

/-- Every `p` in `Omega_m = {1, ..., 6m + 3}` decomposes uniquely as `3*q + r`
    with `q + t = 2*m` and `r ∈ {1, 2, 3}` (zero `Nat.div`, zero `Nat.mod`). -/
theorem omega_decompose (m p : Nat) (hlo : NatLe 1 p) (hhi : NatLe p (6 * m + 3)) :
    ∃ q t : Nat, q + t = 2 * m ∧ (p = 3 * q + 1 ∨ p = 3 * q + 2 ∨ p = 3 * q + 3) := by
  -- Prove by induction on `n` for `1 <= p <= 3*(n + 1)`
  have aux : ∀ (n p : Nat), NatLe 1 p → NatLe p (3 * (n + 1)) →
      ∃ q t : Nat, q + t = n ∧ (p = 3 * q + 1 ∨ p = 3 * q + 2 ∨ p = 3 * q + 3) := by
    intro n
    induction n with
    | zero =>
      intro p h1 h3
      match p with
      | 0 => exact False.elim (nat_not_le_of_lt (nat_zero_lt_succ 0) h1)
      | 1 => exact ⟨0, 0, rfl, Or.inl rfl⟩
      | 2 => exact ⟨0, 0, rfl, Or.inr (Or.inl rfl)⟩
      | 3 => exact ⟨0, 0, rfl, Or.inr (Or.inr rfl)⟩
      | k + 4 =>
        have hlt : NatLt 3 (k + 4) := ⟨k, by rw [nat_add_comm]⟩
        exact False.elim (nat_not_le_of_lt hlt h3)
    | succ n ih =>
      intro p h1 h3
      match nat_trichotomy p (3 * (n + 1)) with
      | Or.inl hlt =>
        let ⟨q, t, hqt, hr⟩ := ih p h1 (natLe_of_lt hlt)
        exact ⟨q, t + 1, by rw [← nat_add_assoc, hqt], hr⟩
      | Or.inr (Or.inl heq) =>
        let ⟨q, t, hqt, hr⟩ := ih p h1 (natLe_of_eq heq)
        exact ⟨q, t + 1, by rw [← nat_add_assoc, hqt], hr⟩
      | Or.inr (Or.inr ⟨k, hk⟩) =>
        -- p = 3*(n+1) + (k + 1) <= 3*(n+1) + 3 => k ∈ {0, 1, 2}
        have h3' : 3 * (n + 2) = 3 * (n + 1) + 3 := nat_mul_succ 3 (n + 1)
        have hkle : NatLe (k + 1) 3 := by
          have hle2 : NatLe (3 * (n + 1) + (k + 1)) (3 * (n + 1) + 3) := by
            rw [hk, ← h3']; exact h3
          exact nat_le_of_add_le_add_right (c := 3 * (n + 1))
            (by rw [nat_add_comm (k + 1) (3 * (n + 1)), nat_add_comm 3 (3 * (n + 1))]; exact hle2)
        match k with
        | 0 => exact ⟨n + 1, 0, rfl, Or.inl hk.symm⟩
        | 1 => exact ⟨n + 1, 0, rfl, Or.inr (Or.inl hk.symm)⟩
        | 2 => exact ⟨n + 1, 0, rfl, Or.inr (Or.inr hk.symm)⟩
        | j + 3 =>
          have hlt : NatLt 3 (j + 4) := ⟨j, by rw [nat_add_comm]⟩
          exact False.elim (nat_not_le_of_lt hlt hkle)
  have h63 : 6 * m + 3 = 3 * (2 * m + 1) := by
    rw [nat_mul_succ 3 (2 * m), ← nat_mul_assoc 3 2 m]
  exact aux (2 * m) p hlo (Eq.subst (motive := fun t => NatLe p t) h63 hhi)

/-- **Universal Center Formula (`p* = 3*m + 2`)**:
    For EVERY `m : Nat` on `Omega_m = {1, ..., 6m + 3}`, at `p* = 3*m + 2`:
    - `classSum m 1 (3*m + 2) = 3*m*(m+1) + 1`
    - `classSum m 2 (3*m + 2) = 3*m*(m+1)`
    - `classSum m 3 (3*m + 2) = 3*m*(m+1) + 1`
    - Balance variance `V(3*m + 2) = 2`. -/
theorem universal_center_exact (m : Nat) :
    classSum m 1 (3 * m + 2) = 3 * (m * (m + 1)) + 1 ∧
    classSum m 2 (3 * m + 2) = 3 * (m * (m + 1)) ∧
    classSum m 3 (3 * m + 2) = 3 * (m * (m + 1)) + 1 ∧
    DZ.eq (triVarianceAt m (3 * m + 2)) (DZ.ofNat 2) := by
  have hmm : m + m = 2 * m := by rw [nat_succ_mul 1 m, nat_one_mul m]
  have hB : 3 * tri m + 3 * tri m = 3 * (m * (m + 1)) := by
    rw [← nat_add_mul 3 3 (tri m), six_mul_tri m]
  have hs1 : classSum m 1 (3 * m + 2) = 3 * (m * (m + 1)) + 1 := by
    have h := classSum_le_identity (m := m) (q := m) (t := m) (c := 1) (d := 1) (e := 2) hmm rfl
    rw [hB, nat_one_mul, nat_one_mul, ← nat_add_assoc] at h
    exact nat_add_right_cancel (by rw [nat_add_right_comm (3 * (m * (m + 1))) 1 m]; exact h)
  have hs2 : classSum m 2 (3 * m + 2) = 3 * (m * (m + 1)) := by
    have h := classSum_le_identity (m := m) (q := m) (t := m) (c := 2) (d := 0) (e := 3) hmm rfl
    rw [hB, nat_zero_mul, nat_zero_mul, nat_add_zero, nat_add_zero] at h
    exact h
  have hs3 : classSum m 3 (3 * m + 2) = 3 * (m * (m + 1)) + 1 := by
    have h := classSum_gt_identity (m := m) (q := m) (t := m) (r := 2) (d := 1) (e := 2) hmm rfl
    rw [hB, nat_one_mul, nat_one_mul, ← nat_add_assoc] at h
    exact nat_add_right_cancel (by rw [nat_add_right_comm (3 * (m * (m + 1))) 1 m]; exact h)
  refine ⟨hs1, hs2, hs3, ?_⟩
  unfold triVarianceAt
  rw [hs1, hs2, hs3]
  let B := DZ.ofNat (3 * (m * (m + 1)))
  have h1 : DZ.eq (DZ.sub (DZ.ofNat (3 * (m * (m + 1)) + 1)) B) (DZ.add DZ.zero DZ.one) :=
    DZ.eq_trans (dz_sub_eq_of_nat_add (a := 3 * (m * (m + 1)) + 1) (b := 0) (c := 3 * (m * (m + 1))) (d := 1) rfl)
      (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) DZ.neg_zero) (DZ.eq_trans (DZ.add_zero _) (DZ.eq_symm (DZ.zero_add DZ.one))))
  have h2 : DZ.eq (DZ.sub B B) DZ.zero := DZ.sub_self B
  have h3 : DZ.eq (DZ.sub (DZ.ofNat (3 * (m * (m + 1)) + 1)) B) (DZ.sub DZ.one DZ.zero) :=
    DZ.eq_trans h1 (DZ.eq_trans (DZ.zero_add DZ.one)
      (DZ.eq_symm (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) DZ.neg_zero) (DZ.add_zero DZ.one))))
  exact DZ.eq_trans (dz_triVariance_shift h1 h2 h3)
    (DZ.eq_trans (dz_var_r2 DZ.zero)
      (DZ.eq_trans (DZ.add_congr (DZ.mul_zero _) (DZ.eq_refl _)) (DZ.zero_add _)))

/-- **Universal Tri-Partition Optimality (Closes Open Frontier #1 at 0 Axioms!)**:
    For EVERY `m : Nat` and EVERY pivot `p` in `Omega_m = {1, ..., 6m + 3}` with `p != 3*m + 2`,
    the integer balance variance satisfies `6 <= V(p)`, strictly beating the unique global
    minimum `V(3*m + 2) = 2`. -/
theorem universal_tripartition_optimality (m p : Nat)
    (hlo : NatLe 1 p) (hhi : NatLe p (6 * m + 3)) (hne : p ≠ 3 * m + 2) :
    DZ.le (DZ.ofNat 6) (triVarianceAt m p) := by
  let ⟨q, t, hqt, hcase⟩ := omega_decompose m p hlo hhi
  let B := DZ.ofNat (3 * tri q + 3 * tri t)
  have h6pos : DZ.pos (DZ.ofNat 6) := (DZ.ofNat_pos_iff 6).mpr (nat_zero_lt_succ 5)
  match hcase with
  | Or.inl hp1 =>
    -- p = 3*q + 1 ∈ C1: S1 - B = 0, S2 - B = (t + 1) - q, S3 - B = 2*((t + 1) - q)
    rw [hp1]
    unfold triVarianceAt
    let w := DZ.sub (DZ.ofNat (t + 1)) (DZ.ofNat q)
    have h1 : DZ.eq (DZ.sub (DZ.ofNat (classSum m 1 (3 * q + 1))) B) DZ.zero := by
      have hid := classSum_le_identity (m := m) (q := q) (t := t) (c := 1) (d := 0) (e := 3) hqt rfl
      rw [nat_zero_mul, nat_zero_mul, nat_add_zero, nat_add_zero] at hid
      rw [hid]; exact DZ.sub_self B
    have h2 : DZ.eq (DZ.sub (DZ.ofNat (classSum m 2 (3 * q + 1))) B) w := by
      have hid := classSum_gt_identity (m := m) (q := q) (t := t) (r := 1) (d := 1) (e := 2) hqt rfl
      rw [nat_one_mul, nat_one_mul] at hid
      exact dz_sub_eq_of_nat_add hid
    have h3 : DZ.eq (DZ.sub (DZ.ofNat (classSum m 3 (3 * q + 1))) B) (DZ.mul (DZ.ofNat 2) w) := by
      have hid := classSum_gt_identity (m := m) (q := q) (t := t) (r := 1) (d := 2) (e := 1) hqt rfl
      exact DZ.eq_trans (dz_sub_eq_of_nat_add hid)
        (DZ.eq_trans (DZ.sub_congr (DZ.ofNat_mul 2 (t + 1)) (DZ.ofNat_mul 2 q))
          (DZ.eq_symm (DZ.mul_sub (DZ.ofNat 2) (DZ.ofNat (t + 1)) (DZ.ofNat q))))
    have hvar : DZ.eq (triVarianceDZ (DZ.ofNat (classSum m 1 (3 * q + 1)))
                                     (DZ.ofNat (classSum m 2 (3 * q + 1)))
                                     (DZ.ofNat (classSum m 3 (3 * q + 1))))
                      (DZ.mul (DZ.ofNat 6) (DZ.mul w w)) :=
      DZ.eq_trans (dz_triVariance_shift h1 h2 h3) (dz_var_arith_prog w).1
    have hw_ne : ¬ DZ.eq w DZ.zero := (dz_odd_ne_zero_of_even_sum hqt).1
    have hle := DZ.mul_le_mul_of_pos_right h6pos (dz_sq_ge_one hw_ne)
    exact DZ.le_congr (DZ.eq_trans (DZ.mul_comm _ _) (DZ.mul_one _))
      (DZ.eq_trans (DZ.mul_comm _ _) (DZ.eq_symm hvar)) hle
  | Or.inr (Or.inl hp2) =>
    -- p = 3*q + 2 ∈ C2, with p ≠ 3*m + 2 => q ≠ t => Δ = q - t ≠ 0 => V = 6*Δ^2 + 2 >= 8 >= 6
    rw [hp2]
    unfold triVarianceAt
    let Δ := DZ.sub (DZ.ofNat q) (DZ.ofNat t)
    have hΔ_ne : ¬ DZ.eq Δ DZ.zero := by
      intro h0
      have hqt_eq : q = t := nat_eq_of_dz_sub_zero h0
      have h2q : 2 * q = 2 * m := by
        rw [nat_succ_mul 1 q, nat_one_mul q, ← hqt, hqt_eq]
      have hqm : q = m := nat_mul_left_cancel (nat_zero_lt_succ 1) h2q
      exact hne (Eq.trans hp2 (congrArg (fun x => 3 * x + 2) hqm))
    have h1 : DZ.eq (DZ.sub (DZ.ofNat (classSum m 1 (3 * q + 2))) B) (DZ.add Δ DZ.one) := by
      have hid := classSum_le_identity (m := m) (q := q) (t := t) (c := 1) (d := 1) (e := 2) hqt rfl
      rw [nat_one_mul, nat_one_mul] at hid
      exact DZ.eq_trans (dz_sub_eq_of_nat_add hid)
        (DZ.eq_trans (DZ.add_congr (dz_ofNat_add_eq q 1) (DZ.eq_refl _))
          (DZ.eq_trans (DZ.add_assoc _ _ _)
            (DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.add_comm _ _)) (DZ.eq_symm (DZ.add_assoc _ _ _)))))
    have h2 : DZ.eq (DZ.sub (DZ.ofNat (classSum m 2 (3 * q + 2))) B) DZ.zero := by
      have hid := classSum_le_identity (m := m) (q := q) (t := t) (c := 2) (d := 0) (e := 3) hqt rfl
      rw [nat_zero_mul, nat_zero_mul, nat_add_zero, nat_add_zero] at hid
      rw [hid]; exact DZ.sub_self B
    have h3 : DZ.eq (DZ.sub (DZ.ofNat (classSum m 3 (3 * q + 2))) B) (DZ.sub DZ.one Δ) := by
      have hid := classSum_gt_identity (m := m) (q := q) (t := t) (r := 2) (d := 1) (e := 2) hqt rfl
      rw [nat_one_mul, nat_one_mul] at hid
      exact DZ.eq_trans (dz_sub_eq_of_nat_add hid)
        (DZ.eq_trans (DZ.add_congr (dz_ofNat_add_eq t 1) (DZ.eq_refl _))
          (DZ.eq_trans (DZ.add_congr (DZ.add_comm (DZ.ofNat t) DZ.one) (DZ.eq_refl _))
            (DZ.eq_trans (DZ.add_assoc DZ.one (DZ.ofNat t) (DZ.neg (DZ.ofNat q)))
              (DZ.add_congr (DZ.eq_refl DZ.one) (DZ.eq_symm (dz_neg_sub (DZ.ofNat q) (DZ.ofNat t)))))))
    have hvar : DZ.eq (triVarianceDZ (DZ.ofNat (classSum m 1 (3 * q + 2)))
                                     (DZ.ofNat (classSum m 2 (3 * q + 2)))
                                     (DZ.ofNat (classSum m 3 (3 * q + 2))))
                      (DZ.add (DZ.mul (DZ.ofNat 6) (DZ.mul Δ Δ)) (DZ.ofNat 2)) :=
      DZ.eq_trans (dz_triVariance_shift h1 h2 h3) (dz_var_r2 Δ)
    have h6le : DZ.le (DZ.ofNat 6) (DZ.mul (DZ.ofNat 6) (DZ.mul Δ Δ)) :=
      DZ.le_congr (DZ.eq_trans (DZ.mul_comm _ _) (DZ.mul_one _)) (DZ.mul_comm _ _)
        (DZ.mul_le_mul_of_pos_right h6pos (dz_sq_ge_one hΔ_ne))
    have hadd2 : DZ.le (DZ.mul (DZ.ofNat 6) (DZ.mul Δ Δ))
                       (DZ.add (DZ.mul (DZ.ofNat 6) (DZ.mul Δ Δ)) (DZ.ofNat 2)) :=
      DZ.le_congr (DZ.zero_add _) (DZ.add_comm _ _)
        (DZ.add_le_add_right _ ((DZ.ofNat_nonneg 2)))
    exact DZ.le_congr (DZ.eq_refl _) (DZ.eq_symm hvar) (DZ.le_trans h6le hadd2)
  | Or.inr (Or.inr hp3) =>
    -- p = 3*q + 3 ∈ C3: S1 - B = 2*((q + 1) - t), S2 - B = (q + 1) - t, S3 - B = 0
    rw [hp3]
    unfold triVarianceAt
    let w := DZ.sub (DZ.ofNat (q + 1)) (DZ.ofNat t)
    have h1 : DZ.eq (DZ.sub (DZ.ofNat (classSum m 1 (3 * q + 3))) B) (DZ.mul (DZ.ofNat 2) w) := by
      have hid := classSum_le_identity (m := m) (q := q) (t := t) (c := 1) (d := 2) (e := 1) hqt rfl
      exact DZ.eq_trans (dz_sub_eq_of_nat_add hid)
        (DZ.eq_trans (DZ.sub_congr (DZ.ofNat_mul 2 (q + 1)) (DZ.ofNat_mul 2 t))
          (DZ.eq_symm (DZ.mul_sub (DZ.ofNat 2) (DZ.ofNat (q + 1)) (DZ.ofNat t))))
    have h2 : DZ.eq (DZ.sub (DZ.ofNat (classSum m 2 (3 * q + 3))) B) w := by
      have hid := classSum_le_identity (m := m) (q := q) (t := t) (c := 2) (d := 1) (e := 2) hqt rfl
      rw [nat_one_mul, nat_one_mul] at hid
      exact dz_sub_eq_of_nat_add hid
    have h3 : DZ.eq (DZ.sub (DZ.ofNat (classSum m 3 (3 * q + 3))) B) DZ.zero := by
      have hid := classSum_le_identity (m := m) (q := q) (t := t) (c := 3) (d := 0) (e := 3) hqt rfl
      rw [nat_zero_mul, nat_zero_mul, nat_add_zero, nat_add_zero] at hid
      rw [hid]; exact DZ.sub_self B
    have hvar : DZ.eq (triVarianceDZ (DZ.ofNat (classSum m 1 (3 * q + 3)))
                                     (DZ.ofNat (classSum m 2 (3 * q + 3)))
                                     (DZ.ofNat (classSum m 3 (3 * q + 3))))
                      (DZ.mul (DZ.ofNat 6) (DZ.mul w w)) :=
      DZ.eq_trans (dz_triVariance_shift h1 h2 h3) (dz_var_arith_prog w).2
    have hw_ne : ¬ DZ.eq w DZ.zero := (dz_odd_ne_zero_of_even_sum hqt).2
    have hle := DZ.mul_le_mul_of_pos_right h6pos (dz_sq_ge_one hw_ne)
    exact DZ.le_congr (DZ.eq_trans (DZ.mul_comm _ _) (DZ.mul_one _))
      (DZ.eq_trans (DZ.mul_comm _ _) (DZ.eq_symm hvar)) hle

/-! ## Section 4: Concrete `Omega_3` (`m = 3`, `|Omega_3| = 21`, Center `11`) & Triple-Lock Witness -/

/-- Exact `Omega_3 = {1, ..., 21}` harmonic center theorem:
    at `p* = 11`, distance sums are `(37, 36, 37)` (`V = 2`), while `V(10) = 6`, `V(12) = 6`,
    and every `p != 11` in `{1, ..., 21}` has `V(p) >= 6`. -/
theorem omega3_center_11_exact :
    classSum 3 1 11 = 37 ∧
    classSum 3 2 11 = 36 ∧
    classSum 3 3 11 = 37 ∧
    DZ.eq (triVarianceAt 3 11) (DZ.ofNat 2) ∧
    (∀ p : Nat, NatLe 1 p → NatLe p 21 → p ≠ 11 → DZ.le (DZ.ofNat 6) (triVarianceAt 3 p)) :=
  let h := universal_center_exact 3
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, fun p hlo hhi hne => universal_tripartition_optimality 3 p hlo hhi hne⟩

/-- **Triple-Lock Witness (`channel_21_triple_lock`)**:
    Locks `21` simultaneously across:
      1. `K_7` pairwise channels (`edgeCount 7 = 21`),
      2. `S3` parity volume of `[2, 1, 4]` (`det3 = ±21`, row sum `7`),
      3. `Omega_3 = {1, ..., 21}` tri-partition domain (`6*3 + 3 = 21`, class size `7`,
         unique global minimizer `11` with `(37, 36, 37)`),
      4. A constructive `21`-path cut-resistant channel surviving every `< 21` relay cut. -/
theorem channel_21_triple_lock :
    edgeCount 7 = 21 ∧
    6 * 3 + 3 = 21 ∧
    2 * 3 + 1 = 7 ∧
    2 + 1 + 4 = 7 ∧
    DZ.eq (det3DZ (DZ.ofNat 1, DZ.ofNat 2, DZ.ofNat 4)
                  (DZ.ofNat 2, DZ.ofNat 1, DZ.ofNat 4)
                  (DZ.ofNat 4, DZ.ofNat 2, DZ.ofNat 1))
          (DZ.ofNat 21) ∧
    (classSum 3 1 11 = 37 ∧ classSum 3 2 11 = 36 ∧ classSum 3 3 11 = 37) ∧
    (∃ ps : List (List Nat), ps.length = 21 ∧ PairwiseDisjoint ps ∧
      ∀ cut : List Nat, NatLt cut.length 21 → ∃ p, InPathList p ps ∧ PathSurvives cut p) :=
  ⟨rfl, rfl, rfl, rfl, det3_214_swap_eq_pos21,
   ⟨omega3_center_11_exact.1, omega3_center_11_exact.2.1, omega3_center_11_exact.2.2.1⟩,
   exists_k_cut_resistant_channel 21⟩

end ChannelTriadic
