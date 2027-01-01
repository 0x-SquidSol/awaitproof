// Finds the routes of a web server in a file: `app.post('/refund', async (req, res) => { … })`. Whatever `app` is, it calls the function for each
// request, with something else each time. That is all that has to be known about it, so this only looks at how it is written.
import ts from 'typescript';

const METHODS = new Set(['get', 'post', 'put', 'patch', 'delete', 'head', 'options', 'all']);
type Fn = ts.ArrowFunction | ts.FunctionExpression;
/** `name` is how the settings call it, such as `POST /refund`. `handler` is what is given last, and `fn` the function in there, if it is written out. */
export type Route = { name: string; handler: ts.Expression; fn?: Fn };

const bare = (e: ts.Expression): ts.Expression => (ts.isParenthesizedExpression(e) || ts.isNonNullExpression(e) || ts.isAsExpression(e) || ts.isSatisfiesExpression(e) ? bare(e.expression) : e);
const isFn = (e: ts.Expression): e is Fn => ts.isArrowFunction(e) || ts.isFunctionExpression(e);
/** The function that is written out here, also if it is given to another one first: `catchErrors(async (req, res) => { … })`. Not if there are two. */
export function functionIn(e: ts.Expression): Fn | undefined {
  const x = bare(e); if (isFn(x)) return x; if (!ts.isCallExpression(x)) return undefined;
  const args = x.arguments.map(bare), fns = args.filter(isFn); return fns.length ? (fns.length === 1 ? fns[0] : undefined) : args.length === 1 ? functionIn(args[0]) : undefined;
}

export function routesIn(file: ts.SourceFile): Route[] {
  const found: Route[] = [], text = (e: ts.Expression | undefined) => (e && ts.isStringLiteralLike(e) ? e.text : undefined);
  const look = (n: ts.Node): void => {
    ts.forEachChild(n, look); if (!ts.isCallExpression(n) || !ts.isPropertyAccessExpression(n.expression) || !METHODS.has(n.expression.name.text)) return;
    let at = text(n.arguments[0]); const handler = n.arguments.at(-1);
    if (at === undefined) for (let on = bare(n.expression.expression); ts.isCallExpression(on) && ts.isPropertyAccessExpression(on.expression); on = bare(on.expression.expression)) if (on.expression.name.text === 'route') { at = text(on.arguments[0]); break; } // `app.route('/refund').post(…)`
    else if (!METHODS.has(on.expression.name.text)) break;
    if (at === undefined || !handler || text(handler) !== undefined) return; const fn = functionIn(handler);
    if (fn || ts.isIdentifier(bare(handler))) found.push({ name: `${n.expression.name.text.toUpperCase()} ${at}`, handler, ...(fn ? { fn } : {}) });
  };
  look(file); return found;
}
